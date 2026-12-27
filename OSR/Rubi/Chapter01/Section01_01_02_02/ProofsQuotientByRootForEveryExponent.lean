module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules001To033
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
public import OSR.Toolkit.QuotientOfRoots
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^2)^p` with a quotient by a root as the new variable, for every exponent

The rule 1.1.2.2 #29 of Rubi 4.17.3.0 substitutes `y = x/(a + b x^2)^(1/2)` for an integer `m` and a fraction `p`, and #33 substitutes `y = x^(2/k)/(a + b x^2)^(1/k)` for
`k = Denominator[p]` and an integer `s = p + (m + 1)/2`. The variants, both refuted over ℂ:

* #29 `PositiveBase`: over ℝ, where `a + b x^2 > 0`, for every `m` and `p`;
* #33 `PositiveVariableAndBase`: over ℝ, where `x > 0` and the base is positive, for `a > 0`, every `m`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule with `k = Denominator[p]` for an integrand that may leave points out, where every power of `y = x^(2/k)/(a + b x^2)^(1/k)` splits. -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_quotient_of_roots {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v 2) (env "p") → ∀ k : ℕ, k ≠ 0 → P.powDefined v (2 * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a" + env "b" * P.pow v 2) (k : 𝕜)⁻¹ ∧
        IsQuotientOfRootsAt P (env "a") (env "a" + env "b" * P.pow v 2) 2 k (env "m") (env "p" + (env "m" + 1) * 2⁻¹) v
          (P.pow v (2 * (k : 𝕜)⁻¹) * (P.pow (env "a" + env "b" * P.pow v 2) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" (.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))) :: .rat (.var "p") :: cs) F' rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  have hs := hs env hc.2.2
  have sq : ∀ u : 𝕜, u ^ 2 = P.pow u 2 := fun u => by simpa using (L.pow.pow_int u 2).symm
  simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b at hc hs hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, -⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, sq, one_mul, mul_one, true_and] at hF ⊢
  have n0 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have hs := fun v hv h1 h2 => hs v hv h1 h2 q₀.den q₀.den_ne_zero
  generalize (q₀.den : 𝕜) = κ at k0 hs ⊢
  refine ⟨κ * P.pow a (p + (m + 1) * 2⁻¹) * 2⁻¹, fun v => 2 * κ⁻¹ * a * (P.pow v (2 * κ⁻¹) * (P.pow (a + b * P.pow v 2) κ⁻¹)⁻¹) * v⁻¹ * (a + b * P.pow v 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined v m := by simp only [hv]
  have h2 : P.powDefined (a + b * P.pow v 2) p := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ h0
  have h1 : P.powDefined v 2 := by simpa using L.pow.int_defined v 2 v0
  obtain ⟨g1, g2, h⟩ := hs v hv.2 h0 h2
  have W0 := L.pow.ne_zero _ _ h2
  have R0 := L.alg.ne_zero _ _ g2
  have Z0 := L.alg.ne_zero _ _ g1
  have a0 := L.pow.ne_zero _ _ h.coeff
  obtain ⟨j1, j2, j3⟩ := L.quotient_of_roots_integrand (B := b) rfl k0 n0 v0 rfl h2 h
  have hd := hasStrictDerivAt_quotient_of_roots (A := a) v0 W0 R0 rfl (L.hasStrictDerivAt_root_of_power g1) (L.hasStrictDerivAt_root_of_binomial h1 g2)
  have t1 := h.pow_κ.1
  have t2 := h.pow_e.1
  have t3 := h.coeff
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, rfl⟩, ?_, j3⟩
  all_goals simp only [g1, g2, h1, R0, Z0, a0, v0, W0, n0, k0, j1, j2, t1, t2, t3, mul_eq_zero, inv_eq_zero, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true]

/-- Over ℝ for `a > 0`, where `x > 0` and `a + b x^2 > 0`: every `m` and every rational `p`. -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase : CalculusRule := { rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.id ++ "PositiveVariableAndBase"
  conditions := [.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .rat (.var "p"),
    .gt (.var "a") (.int 0)]
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]
  description := "Rubi 4.17.3.0 1.1.2.2 #33: every m for a > 0 where x and the base are positive" }

/-- The heads `rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase_holds_real : rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos (n := 2) two_ne_zero (b := env "b") (.inl hc.2.2)
    simp only [Real.rpow_ofNat] at h
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h2⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0)])
      (F' := undefinedOnBranchCutsOf rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a" + ρ "b" * ρ "x" ^ (2 : ℝ)) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw _ _ k k0 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, by rw [Real.rpow_ofNat]; exact h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a" + env "b" * v ^ (2 : ℝ) := by simpa using hw
      exact ⟨.inl hw.1, .inl hw.2, isQuotientOfRootsAt_real (Nat.cast_ne_zero.2 k0) two_ne_zero hw.1 hw.2 hc⟩

/-- The values for the counterexample over ℂ: `m = 0`, and the others are 1. -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample : String → ℂ := fun v => if v = "m" then 0 else 1

/-- Over ℂ at `a = b = p = 1`, `m = 0`, `x = i/2`: the integrand is `3/4`, but `y = x^2/(1 + x^2) = -1/3`, and `y^(-1/2)` has no value. -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase_not_holds_complex : ¬rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E, hE, h⟩ := exists_substitutionHolds_complex_with_functions_equal_one ⟨rfl, rfl, rfl⟩ h
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) := (hE Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads (withFunctionsEqualOne E)
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (withFunctionsEqualOne E)) hD (A := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample) (m := "p") (q := 1)
    (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample])
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_) h
  · simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine .inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      exact Nat.cast_one.symm
    · exact ⟨trivial, 1, by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution]
    read_rule
    simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample]
    exact ⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩
  · have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
    have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E)) (Function.update rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 1 = z := fun z => Complex.cpow_one z
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, f1, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    simp only [show rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.x = "x" from rfl] at h1
    read_rule at h1
    simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, f1] at h1
    refine not_powDefined_neg_half (E := withFunctionsEqualOne E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase_not_holds_with_principal_values : ¬rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.HoldsWithPrincipalValuesWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hE := admits_withFunctionsEqualOne hE
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) := (hE Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads (withFunctionsEqualOne E)
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (withFunctionsEqualOne E)) hD (A := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample) (m := "p") (q := 1)
    (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample])
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample (by constants_off_cuts [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution]) (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_)
  · simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine .inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      exact Nat.cast_one.symm
    · exact ⟨trivial, 1, by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution]
    read_rule
    simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample]
    exact ⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩
  · have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
    have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E)) (Function.update rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 1 = z := fun z => Complex.cpow_one z
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, f1, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    read_rule at h1
    simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionQuotientOnCutSample, f1] at h1
    refine not_powDefined_neg_half (E := withFunctionsEqualOne E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

/-- Over ℝ, where `a + b x^2 > 0`: every `m` and `p`, if `a > 0` or `p + (m + 1)/2` is an integer. For an integer `p`, `a` or `b` must be positive. -/
def rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "a") (.int 0),
    .or (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.var "a") (.int 0)),
    .or (.nint (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]
  description := "Rubi 4.17.3.0 1.1.2.2 #29: every m and p where the base is positive" }

/-- The heads `rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase, rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos (n := 2) two_ne_zero (hc.2.2.resolve_left (not_not.2 hp))
    simp only [Real.rpow_ofNat] at h
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h2⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.substitution_holds_with_locally_constant_factor (cs := rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution.body [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))])
      (F := rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution.body) (fun ρ => 0 < ρ "a" + ρ "b" * ρ "x" ^ 2) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc t hF => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 _ (List.mem_singleton_self _)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · have sq : ∀ u : ℝ, u ^ 2 = (PowerExtension.realWithHeads E).pow u 2 := fun u => (Real.rpow_ofNat u 2).symm
      simp only [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase, rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
      read_rule at hc hF ⊢
      generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b at hc hF ⊢
      simp only [sq, one_mul] at hF ⊢
      refine ⟨(PowerExtension.realWithHeads E).pow a (p + (m + 1) * 2⁻¹), fun v => a * ((PowerExtension.realWithHeads E).pow (a + b * (PowerExtension.realWithHeads E).pow v 2) 2⁻¹)⁻¹ * (a + b * (PowerExtension.realWithHeads E).pow v 2)⁻¹, ?_⟩
      filter_upwards [hF] with v hv
      have h0 : (PowerExtension.realWithHeads E).powDefined v m := by simp only [hv]
      have h2 : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow v 2) p := by simp only [hv]
      have hw : 0 < a + b * v ^ (2 : ℝ) := hv.2
      have v0 := L.pow.ne_zero _ _ h0
      have h1 : v ≠ 0 ∧ ∃ k : ℤ, (2 : ℝ) = k := ⟨v0, 2, by norm_num⟩
      have ha : 0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, p + (m + 1) * (2 : ℝ)⁻¹ = k := hc.2.1.symm.imp_right fun h => ⟨hc.1, h⟩
      have hR := isQuotientByRootAt_real (E := E) (p := p) two_ne_zero (.inr h1) h0 hw ha
      obtain ⟨a0, k1, k2, k3⟩ := L.quotient_by_root_integrand rfl h2 hR
      have hd := L.hasStrictDerivAt_quotient_by_root two_ne_zero (.inr h1) hR.root
      have R0 := L.alg.ne_zero _ _ hR.root
      have W0 := L.pow.ne_zero _ _ h2
      have t1 := hR.pow_m.1
      have t2 := hR.pow_n.1
      have t3 := hR.root
      have t4 := hR.ratio
      have t5 := hR.shifted
      refine ⟨⟨?_, hd, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero W0)⟩, ⟨?_, hR.split⟩, ?_, k3⟩
      all_goals simp only [t1, t2, t3, t4, t5, k1, k2, R0, W0, a0, v0, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true]

/-- `a = b = m = p = 1`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionNegativeBaseSample : String → ℂ := fun _ => 1

/-- Over ℂ at `a = b = m = p = 1`, `x = 2 i`: the integrand has a value, and `y = x/(1 + x^2)^(1/2)` has none, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  have e : (1 : ℂ) + (2 * Complex.I) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq]; norm_num
  refine not_substitutionHoldsForAllExponents_of_variable_undefined rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionNegativeBaseSample (2 * Complex.I) (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inr (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  · have k : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show 2 * Complex.I ≠ 0 by simp), k.eventually_ne (show (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0 by rw [e]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase, rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitution]
    read_rule
    simp [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionNegativeBaseSample]
    exact ⟨.inr ⟨h1, 1, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [show rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionPositiveBase.x = "x" from rfl] at h
    read_rule at h
    simp [rubi01_01_02_02Rule029XPowerTimesQuadraticBinomialPowerSubstitutionNegativeBaseSample, mul_pow] at h
    have h3 : ¬(PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (-3) (2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int k hk
    refine h3 ?_
    have h4 := h.1
    norm_num at h4
    rcases h4 with ⟨n, hn⟩ | h4
    · exact (two_inv_ne_int n (by rw [← hn]; norm_num)).elim
    · rwa [one_div] at h4

end OSR.Rubi
