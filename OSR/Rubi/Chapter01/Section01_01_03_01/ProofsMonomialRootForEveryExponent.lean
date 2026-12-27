module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
public import OSR.Toolkit.RootsOfMonomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b (c x^q)^n)^p` for every exponent `n`

RUBI's rules 1.1.3.1 #53 and 4.16 1.1.3.1 #50 substitute `y = (c x^q)^(1/q)`:
`∫ (a + b (c x^q)^n)^p dx = (x/y) ∫ (a + b y^(n q))^p dy`,
for an `n` that is not an integer, with `n q ∈ ℤ`. The variants:

* `PositiveBase`: over ℝ, for every other `n`, and for integers `n` if `c > 0` and `q` is not an odd integer;
* `AbsoluteBase`: over ℝ with `y = |c x^q|^(1/q)`, for every `n` that is not an odd integer;
* `AwayFromBranchCuts`: over ℂ, off the cut of `c x^q`, integers `n` included;
* `PositiveCoefficientOffCut`: over ℝ, for `c > 0` and every `n` and `q`, where `c x^q > 0`.

Each is refuted over the other field.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ: every `n` that is not an integer, and every `n` if `c > 0` and `q` is not an odd integer. Then `c x^q` is positive wherever the integrand has a value. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_01Rule053BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule053BinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "q") (.int 0),
    .or (.nint (.var "n")) (.gt (.var "c") (.int 0)),
    .or (.nint (.var "n")) (.or (.nint (.var "q")) (.int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #53: every n over ℝ where c x^q is positive" }

/-- The heads `rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- Over ℝ: every `n` that is not an odd integer, with `y = |c x^q|^(1/q)`. No point is left out where `c x^q` is negative. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase : CalculusRule := { rubi01_01_03_01Rule053BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule053BinomialPowerSubstitution.id ++ "AbsoluteBase"
  conditions := [.ne (.var "q") (.int 0),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app1 .abs (.app2 .mul (.var "c") (.pow (.var "x") (.var "q")))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.int (-1)))) (.var "I1"))
  substs := [("I1", (.pow (.app1 .abs (.app2 .mul (.var "c") (.pow (.var "x") (.var "q")))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #53: every n that is not an odd integer, with an absolute value" }

/-- The heads `rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase` uses, with their registered meanings. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.heads : List HeadSemantics := []

/-- Over ℂ, off the cut of `c x^q`: integers `n` are allowed, and `n q` need not be an integer if `1/q` is a real number from -1 to 1. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_01Rule053BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule053BinomialPowerSubstitution.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "q") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.int 1) (.pow (.var "q") (.int (-1)))),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.pow (.var "q") (.int (-1))) (.int (-1)))]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))]
  description := "Rubi 4.17.3.0 1.1.3.1 #53: every n off the cut of c x^q" }

/-- The heads `rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Over ℝ, for `c > 0` and every `n` and `q`, where `c x^q` is positive. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut : CalculusRule := { rubi01_01_03_01Rule053BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule053BinomialPowerSubstitution.id ++ "PositiveCoefficientOffCut"
  conditions := [.ne (.var "q") (.int 0),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))]
  description := "Rubi 4.17.3.0 1.1.3.1 #53: every n for c > 0, where c x^q is positive" }

/-- The heads `rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut` uses, with their registered meanings. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.binomial_power_substitution (cs := rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.conditions) (y := rootOfMonomial) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc v _ h1 h2 => ?_
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase] at hc
  read_rule at hc
  have hw := monomial_pos_of_powDefined h1 h2 hc.2.1 hc.2.2
  exact rootOfMonomial_isRootOfMonomialAt_real hc.1 h1 hw

theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase_holds_real : rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.binomial_power_substitution (cs := rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.conditions) (y := rootOfAbsoluteMonomial) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc v _ h1 h2 => ?_
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase] at hc
  read_rule at hc
  have h := rootOfAbsoluteMonomial_isRootOfMonomialAt_real hc.1 h1 h2 (hc.2.imp id fun ⟨k, hk⟩ => ⟨k, by rw [← hk]; ring⟩)
  exact h.1

theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts, List.forall_mem_cons] at hc
    have q0 : env "q" ≠ 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers] using hc.1.2.2
    simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule053BinomialPowerSubstitution, DefinedWithPowers, evalWithPowers] at hF ⊢
    have hq := hF.1.1
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul ((PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hF.1.2.self_of_nhds)
    exact ⟨hq.filter_mono nhdsWithin_le_nhds, ((HasNonzeroDerivativeNear.var t).pow q0 hq).const_mul c0⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.binomial_power_substitution (cs := rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.conditions) (y := rootOfMonomial) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule053BinomialPowerSubstitution.body [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))])
      (fun ρ => ρ "c" * ρ "x" ^ ρ "q" ∈ Complex.slitPlane) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw h1 h2 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have hw : env "c" * v ^ env "q" ∈ Complex.slitPlane := by simpa using hw
      exact rootOfMonomial_isRootOfMonomialAt_complex hc.1 h1 hw (int_or_inverse_real_of_conditions hc.2.1 hc.2.2)

theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut_holds_real : rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.heads]) (fun E env hc ht => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    obtain ⟨t, ht⟩ := ht
    have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut, rubi01_01_03_01Rule053BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    obtain ⟨s, hs, h⟩ := exists_pos_of_binomial_of_monomial hc.2.1 hc.1 hc.2.2 ht.1.2 ht.2
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h2⟩, h3⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.binomial_power_substitution (cs := rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.conditions) (y := rootOfMonomial) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule053BinomialPowerSubstitution.body [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))])
      (fun ρ => 0 < ρ "c" * ρ "x" ^ ρ "q") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw h1 h2 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut] at hc
      read_rule at hc
      have hw : 0 < env "c" * v ^ env "q" := by simpa using hw
      exact rootOfMonomial_isRootOfMonomialAt_real hc.1 h1 hw

/-- `q = 2` and `n = p = b = 1`, with `c` as given; the others are `0`. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionSample {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) : String → 𝕜 := fun s => if s = "q" then 2 else if s = "c" then c else if s = "n" ∨ s = "p" ∨ s = "b" then 1 else 0

/-- Where `y = (c x^2)^(1/2)` has no value, the rule is wrong. -/
theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionSample_not_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hint : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k) {c t : 𝕜} (c0 : c ≠ 0) (t0 : t ≠ 0) (hy : ¬P.powDefined (c * P.pow t 2) (1 * 2⁻¹))
    {cs : List Condition} {G H : Expr} (hc : ∀ k ∈ cs, ConditionHoldsWithPowers I P (rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c) k) :
    ¬SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Rule053BinomialPowerSubstitution.body G [("I1", H)] [("I1", rootOfMonomial)] := by
  have sq : rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c "q" = 2 := by simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample]
  have sc : rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c "c" = c := by simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample]
  have sn : rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c "n" = 1 := by simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample]
  have sp : rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c "p" = 1 := by simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample]
  have sb : rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c "b" = 1 := by simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample]
  have sa : rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c "a" = 0 := by simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample]
  refine not_substitutionHoldsForAllExponents_of_variable_undefined (rubi01_01_03_01Rule053BinomialPowerSubstitutionSample c) t hc ?_ ?_
  · filter_upwards [isOpen_ne.mem_nhds t0] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_01Rule053BinomialPowerSubstitution]
    read_rule
    simp only [sq, sc, sn, sp, sb, sa]
    have h1 : P.powDefined v 2 := by simpa using hint v 2 hv
    have h2 : P.powDefined (c * P.pow v 2) 1 := by simpa using hint _ 1 (mul_ne_zero c0 (L.alg.ne_zero _ _ h1))
    have h3 : P.powDefined (0 + 1 * P.pow (c * P.pow v 2) 1) 1 := by simpa using hint _ 1 (L.alg.ne_zero _ _ h2)
    exact ⟨⟨h1, h2⟩, h3⟩
  · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
    simp only [rootOfMonomial]
    read_rule
    simp only [sq, sc]
    exact fun h => h.2.2.elim (fun h => absurd h.1 (by decide)) hy

/-- Over ℂ, at `q = 2`, `n = p = b = c = 1`, the others `0`, and `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) one_ne_zero Complex.I_ne_zero
    (not_powDefined_sqrt_sq_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
  · exact complexWithHeads_zero_lt_one _
  · exact complexWithHeads_two_mul_inv_int _

/-- Over ℂ, at `q = 2`, `n = p = b = c = 1`, the others `0`, and `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut_not_holds_complex : ¬rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) one_ne_zero Complex.I_ne_zero
    (not_powDefined_sqrt_sq_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficientOffCut, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact complexWithHeads_zero_lt_one _

/-- Over ℝ, at `q = 2`, `n = p = b = 1`, `c = -1`, the others `0`, and `x = 1`: the integrand is `-1`, and `y = (-x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts_not_holds_real : ¬rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| fun h => by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.realWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (c := -1) (t := 1) (by norm_num) one_ne_zero
    (not_powDefined_sqrt_neg_sq_real _) (fun k hk => ?_) (substitutionHolds_of_nil_real ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

/-- `a = c = q = 1`; the others are `0`. -/
def rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBaseSample : String → ℂ := fun s => if s = "a" ∨ s = "c" ∨ s = "q" then 1 else 0

/-- Over ℂ, at `a = c = q = 1`, the others `0`, and `x = 1`: the new integral is `y + C` with `y = |x|`, and `C x/|x|` is not constant. -/
theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase_not_holds_complex : ¬rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_substitution_of_result_abs rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBaseSample (fun k hk => ?_) ?_ (fun Φ v hv => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with v hv
    simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase, rubi01_01_03_01Rule053BinomialPowerSubstitution, rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBaseSample, DefinedWithPowers, evalWithPowers]
    have h0 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined u 0 := fun u hu => .inr ⟨hu, 0, by simp⟩
    have h1 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v 1 := .inr ⟨hv, 1, by simp⟩
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow v 1 ≠ 0 := by change v ^ (1 : ℂ) ≠ 0; simpa using hv
    exact ⟨⟨h1, h0 _ h2⟩, h0 1 one_ne_zero⟩
  · simp [rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBase, rubi01_01_03_01Rule053BinomialPowerSubstitutionAbsoluteBaseSample, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]
    have e1 : ∀ u : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow u 1 = u := Complex.cpow_one
    have e2 : ∀ u : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow u (-1) = u⁻¹ := Complex.cpow_neg_one
    have e3 : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fn .abs u = ((‖u‖ : ℝ) : ℂ) := fun _ => rfl
    simp only [e1, e2, e3, inv_one]

/-- Over ℝ: every `n` that is not an integer, and every `n` if `c > 0` and `q` is not an odd integer. Then `c x^q` is positive wherever the integrand has a value. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "q") (.int 0),
    .or (.nint (.var "n")) (.gt (.var "c") (.int 0)),
    .or (.nint (.var "n")) (.or (.nint (.var "q")) (.int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))))]
  description := "RUBI 4.16 1.1.3.1 #50: every n over ℝ where c x^q is positive" }

/-- The heads `rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- Over ℝ: every `n` that is not an odd integer, with `y = |c x^q|^(1/q)`. No point is left out where `c x^q` is negative. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase : CalculusRule := { rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.id ++ "AbsoluteBase"
  conditions := [.ne (.var "q") (.int 0),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app1 .abs (.app2 .mul (.var "c") (.pow (.var "x") (.var "q")))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.int (-1)))) (.var "I1"))
  substs := [("I1", (.pow (.app1 .abs (.app2 .mul (.var "c") (.pow (.var "x") (.var "q")))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  description := "RUBI 4.16 1.1.3.1 #50: every n that is not an odd integer, with an absolute value" }

/-- The heads `rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.heads : List HeadSemantics := []

/-- Over ℂ, off the cut of `c x^q`: integers `n` are allowed, and `n q` need not be an integer if `1/q` is a real number from -1 to 1. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "q") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.int 1) (.pow (.var "q") (.int (-1)))),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.pow (.var "q") (.int (-1))) (.int (-1)))]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))]
  description := "RUBI 4.16 1.1.3.1 #50: every n off the cut of c x^q" }

/-- The heads `rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Over ℝ, for `c > 0` and every `n` and `q`, where `c x^q` is positive. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut : CalculusRule := { rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.id ++ "PositiveCoefficientOffCut"
  conditions := [.ne (.var "q") (.int 0),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))]
  description := "RUBI 4.16 1.1.3.1 #50: every n for c > 0, where c x^q is positive" }

/-- The heads `rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.heads : List HeadSemantics := []

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.conditions) (y := rootOfMonomial) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc v _ h1 h2 => ?_
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase] at hc
  read_rule at hc
  have hw := monomial_pos_of_powDefined h1 h2 hc.2.1 hc.2.2
  exact rootOfMonomial_isRootOfMonomialAt_real hc.1 h1 hw

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase_holds_real : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.conditions) (y := rootOfAbsoluteMonomial) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc v _ h1 h2 => ?_
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase] at hc
  read_rule at hc
  have h := rootOfAbsoluteMonomial_isRootOfMonomialAt_real hc.1 h1 h2 (hc.2.imp id fun ⟨k, hk⟩ => ⟨k, by rw [← hk]; ring⟩)
  exact h.1

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts, List.forall_mem_cons] at hc
    have q0 : env "q" ≠ 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers] using hc.1.2.2
    simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution, DefinedWithPowers, evalWithPowers] at hF ⊢
    have hq := hF.1.1
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul ((PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hF.1.2.self_of_nhds)
    exact ⟨hq.filter_mono nhdsWithin_le_nhds, ((HasNonzeroDerivativeNear.var t).pow q0 hq).const_mul c0⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.conditions) (y := rootOfMonomial) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.body [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))])
      (fun ρ => ρ "c" * ρ "x" ^ ρ "q" ∈ Complex.slitPlane) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw h1 h2 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have hw : env "c" * v ^ env "q" ∈ Complex.slitPlane := by simpa using hw
      exact rootOfMonomial_isRootOfMonomialAt_complex hc.1 h1 hw (int_or_inverse_real_of_conditions hc.2.1 hc.2.2)

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut_holds_real : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.heads]) (fun E env hc ht => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    obtain ⟨t, ht⟩ := ht
    have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    obtain ⟨s, hs, h⟩ := exists_pos_of_binomial_of_monomial hc.2.1 hc.1 hc.2.2 ht.1.2 ht.2
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h2⟩, h3⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.conditions) (y := rootOfMonomial) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.body [.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))])
      (fun ρ => 0 < ρ "c" * ρ "x" ^ ρ "q") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw h1 h2 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut] at hc
      read_rule at hc
      have hw : 0 < env "c" * v ^ env "q" := by simpa using hw
      exact rootOfMonomial_isRootOfMonomialAt_real hc.1 h1 hw

/-- `q = 2` and `n = p = b = 1`, with `c` as given; the others are `0`. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) : String → 𝕜 := fun s => if s = "q" then 2 else if s = "c" then c else if s = "n" ∨ s = "p" ∨ s = "b" then 1 else 0

/-- Where `y = (c x^2)^(1/2)` has no value, the rule is wrong. -/
theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample_not_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hint : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k) {c t : 𝕜} (c0 : c ≠ 0) (t0 : t ≠ 0) (hy : ¬P.powDefined (c * P.pow t 2) (1 * 2⁻¹))
    {cs : List Condition} {G H : Expr} (hc : ∀ k ∈ cs, ConditionHoldsWithPowers I P (rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c) k) :
    ¬SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.body G [("I1", H)] [("I1", rootOfMonomial)] := by
  have sq : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c "q" = 2 := by simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample]
  have sc : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c "c" = c := by simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample]
  have sn : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c "n" = 1 := by simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample]
  have sp : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c "p" = 1 := by simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample]
  have sb : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c "b" = 1 := by simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample]
  have sa : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c "a" = 0 := by simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample]
  refine not_substitutionHoldsForAllExponents_of_variable_undefined (rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample c) t hc ?_ ?_
  · filter_upwards [isOpen_ne.mem_nhds t0] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution]
    read_rule
    simp only [sq, sc, sn, sp, sb, sa]
    have h1 : P.powDefined v 2 := by simpa using hint v 2 hv
    have h2 : P.powDefined (c * P.pow v 2) 1 := by simpa using hint _ 1 (mul_ne_zero c0 (L.alg.ne_zero _ _ h1))
    have h3 : P.powDefined (0 + 1 * P.pow (c * P.pow v 2) 1) 1 := by simpa using hint _ 1 (L.alg.ne_zero _ _ h2)
    exact ⟨⟨h1, h2⟩, h3⟩
  · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
    simp only [rootOfMonomial]
    read_rule
    simp only [sq, sc]
    exact fun h => h.2.2.elim (fun h => absurd h.1 (by decide)) hy

/-- Over ℂ, at `q = 2`, `n = p = b = c = 1`, the others `0`, and `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) one_ne_zero Complex.I_ne_zero
    (not_powDefined_sqrt_sq_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
  · exact complexWithHeads_zero_lt_one _
  · exact complexWithHeads_two_mul_inv_int _

/-- Over ℂ, at `q = 2`, `n = p = b = c = 1`, the others `0`, and `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut_not_holds_complex : ¬rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) one_ne_zero Complex.I_ne_zero
    (not_powDefined_sqrt_sq_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficientOffCut, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact complexWithHeads_zero_lt_one _

/-- Over ℝ, at `q = 2`, `n = p = b = 1`, `c = -1`, the others `0`, and `x = 1`: the integrand is `-1`, and `y = (-x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts_not_holds_real : ¬rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| fun h => by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample_not_substitution (InterpretationLaws.realWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (c := -1) (t := 1) (by norm_num) one_ne_zero
    (not_powDefined_sqrt_neg_sq_real _) (fun k hk => ?_) (substitutionHolds_of_nil_real ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

/-- `a = c = q = 1`; the others are `0`. -/
def rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBaseSample : String → ℂ := fun s => if s = "a" ∨ s = "c" ∨ s = "q" then 1 else 0

/-- Over ℂ, at `a = c = q = 1`, the others `0`, and `x = 1`: the new integral is `y + C` with `y = |x|`, and `C x/|x|` is not constant. -/
theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase_not_holds_complex : ¬rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_substitution_of_result_abs rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBaseSample (fun k hk => ?_) ?_ (fun Φ v hv => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with v hv
    simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBaseSample, DefinedWithPowers, evalWithPowers]
    have h0 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined u 0 := fun u hu => .inr ⟨hu, 0, by simp⟩
    have h1 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v 1 := .inr ⟨hv, 1, by simp⟩
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow v 1 ≠ 0 := by change v ^ (1 : ℂ) ≠ 0; simpa using hv
    exact ⟨⟨h1, h0 _ h2⟩, h0 1 one_ne_zero⟩
  · simp [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBase, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionAbsoluteBaseSample, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]
    have e1 : ∀ u : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow u 1 = u := Complex.cpow_one
    have e2 : ∀ u : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow u (-1) = u⁻¹ := Complex.cpow_neg_one
    have e3 : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fn .abs u = ((‖u‖ : ℝ) : ℂ) := fun _ => rfl
    simp only [e1, e2, e3, inv_one]

end OSR.Rubi
