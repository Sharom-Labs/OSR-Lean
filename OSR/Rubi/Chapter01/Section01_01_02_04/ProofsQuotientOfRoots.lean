module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.QuotientOfRoots
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^2)^p (c + d x^2)^q` with `y = x^(2/k)/(a + b x^2)^(1/k)` for every exponent

The rule 1.1.2.4 #56 of Rubi 4.17.3.0 substitutes this `y` for `k = Denominator[p]`, an integer `q` and an integer `s = p + (m + 1)/2`. The variant for every `s` and `q`:

* `PositiveVariableAndBase`: over ℝ, where `x > 0` and the base is positive, for `a > 0`, every `m`. It is refuted over ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where every power of `y = x^(2/k)/(a + b x^2)^(1/k)` with `k = Denominator[p]` splits, and `(a/w (c + d x^2))^q` does. -/
theorem rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_quotient_of_roots {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v 2) (env "p") → P.powDefined (env "c" + env "d" * P.pow v 2) (env "q") →
        (P.powDefined (env "a" * (env "a" + env "b" * P.pow v 2)⁻¹) (env "q") ∧ P.powDefined (env "a" * (env "a" + env "b" * P.pow v 2)⁻¹ * (env "c" + env "d" * P.pow v 2)) (env "q") ∧
          P.pow (env "a" * (env "a" + env "b" * P.pow v 2)⁻¹ * (env "c" + env "d" * P.pow v 2)) (env "q") = P.pow (env "a" * (env "a" + env "b" * P.pow v 2)⁻¹) (env "q") * P.pow (env "c" + env "d" * P.pow v 2) (env "q")) ∧
        ∀ k : ℕ, k ≠ 0 → P.powDefined v (2 * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a" + env "b" * P.pow v 2) (k : 𝕜)⁻¹ ∧
          IsQuotientOfRootsAt P (env "a") (env "a" + env "b" * P.pow v 2) 2 k (env "m") (env "p" + (env "m" + 1) * 2⁻¹) v
            (P.pow v (2 * (k : 𝕜)⁻¹) * (P.pow (env "a" + env "b" * P.pow v 2) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" (.rat (.var "p") :: cs) F' rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  have hs := hs env hc.2
  have sq : ∀ u : 𝕜, u ^ 2 = P.pow u 2 := fun u => by simpa using (L.pow.pow_int u 2).symm
  simp only [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "q" = q at hc hs hF den ⊢
  obtain ⟨⟨q₀, hq⟩, -⟩ := hc
  have n0 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  simp only [d1, d2, sq, one_mul, mul_one, true_and] at hF ⊢
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have hs := fun v hv h2 h3 h4 => (hs v hv h2 h3 h4).imp id fun h => h q₀.den q₀.den_ne_zero
  generalize (q₀.den : 𝕜) = κ at k0 hs ⊢
  have x1 : κ * (m + 1) * 2⁻¹ + -1 = κ * ((m + 1) * 2⁻¹) + -1 := by ring
  have x2 : p + q + (m + 1) * 2⁻¹ + 1 = p + (m + 1) * 2⁻¹ + q + 1 := by ring
  rw [x1, x2]
  refine ⟨κ * P.pow a (p + (m + 1) * 2⁻¹) * 2⁻¹, fun v => 2 * κ⁻¹ * a * (P.pow v (2 * κ⁻¹) * (P.pow (a + b * P.pow v 2) κ⁻¹)⁻¹) * v⁻¹ * (a + b * P.pow v 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ h0
  have h1 : P.powDefined v 2 := by simpa using L.pow.int_defined v 2 v0
  have h2 : P.powDefined (a + b * P.pow v 2) p := by simp only [hv]
  have h3 : P.powDefined (c + d * P.pow v 2) q := by simp only [hv]
  obtain ⟨⟨u1, u2⟩, g1, g2, h⟩ := hs v hv.2 h0 h2 h3
  have W0 := L.pow.ne_zero _ _ h2
  have R0 := L.alg.ne_zero _ _ g2
  have Z0 := L.alg.ne_zero _ _ g1
  have a0 := L.pow.ne_zero _ _ h.coeff
  obtain ⟨j0, j1, j2, j3⟩ := L.quotient_of_roots_integrand_with_factor (B := b) rfl k0 n0 v0 rfl h2 h u1 u2
  have hd := hasStrictDerivAt_quotient_of_roots (A := a) v0 W0 R0 rfl (L.hasStrictDerivAt_root_of_power g1) (L.hasStrictDerivAt_root_of_binomial h1 g2)
  have t1 := h.pow_κ.1
  have t2 := h.pow_e.1
  have t3 := h.coeff
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, rfl⟩, ?_, j3⟩
  all_goals simp only [g1, g2, h1, R0, Z0, a0, v0, W0, n0, k0, j0, j1, j2, t1, t2, t3, mul_eq_zero, inv_eq_zero, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true]

/-- Over ℝ for `a > 0`, where `x > 0` and `a + b x^2 > 0`: every `m` and every rational `p`. For a `q` that is no integer, `c > 0`, or `d > 0` and `b ≥ 0`. -/
def rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase : CalculusRule := { rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution with
  id := rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.id ++ "PositiveVariableAndBase"
  conditions := [.rat (.var "p"),
    .gt (.var "a") (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))),
    .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.ge (.var "b") (.int 0)))]
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]
  description := "Rubi 4.17.3.0 1.1.2.4 #56: every m and q for a > 0 where x and the base are positive" }

/-- The heads `rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase_holds_real : rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc ⟨t, ht⟩
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution] at hc ht ⊢
    read_rule at hc
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      have h := ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds).2
      read_rule at h
      by_contra h0
      push Not at h0
      exact L.pow.ne_zero _ _ h (by rw [h0.1, h0.2, zero_mul, add_zero])
    obtain ⟨s, h⟩ : ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < env "a" + env "b" * v ^ (2 : ℝ) ∧ (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * v ^ (2 : ℝ)) (env "q") := by
      by_cases hq : ∃ k : ℤ, env "q" = k
      · obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos_and_ne (b := env "b") two_ne_zero (.inl hc.2.1) hcd
        exact ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, .inr ⟨h3, hq⟩⟩⟩
      · obtain ⟨s, -, h⟩ := exists_pos_of_real_binomials_pos (b := env "b") (c := env "c") (d := env "d") two_ne_zero hc.2.1 ((hc.2.2.1.resolve_left hq).elim .inl fun h1 => (hc.2.2.2.resolve_left hq).imp id fun h2 => ⟨h1, h2.elim le_of_lt ge_of_eq⟩)
        exact ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, .inl h3⟩⟩
    simp only [Real.rpow_ofNat] at h
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h2⟩, h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0), .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))), .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.ge (.var "b") (.int 0)))])
      (F' := undefinedOnBranchCutsOf rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a" + ρ "b" * ρ "x" ^ (2 : ℝ)) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw _ _ h4 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, by rw [Real.rpow_ofNat]; exact h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a" + env "b" * v ^ (2 : ℝ) := by simpa using hw
      obtain ⟨hv, hW⟩ := hw
      have hU := mul_pos hc.1 (inv_pos.2 hW)
      exact ⟨⟨.inl hU, powDefined_mul_real_of_pos hU h4⟩, fun k k0 => ⟨.inl hv, .inl hW, isQuotientOfRootsAt_real (Nat.cast_ne_zero.2 k0) two_ne_zero hv hW hc.1⟩⟩

/-- The values for the counterexample over ℂ: `m = d = q = 0`, and the others are 1. -/
def rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample : String → ℂ := fun v => if v = "m" ∨ v = "d" ∨ v = "q" then 0 else 1

/-- Over ℂ at `a = b = c = p = 1`, `m = d = q = 0`, `x = i/2`: the integrand is `3/4`, but `y = x^2/(1 + x^2) = -1/3`, and `y^(-1/2)` has no value. -/
theorem rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase_not_holds_complex : ¬rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E₀, hE, h⟩ := exists_substitutionHolds_complex_with_functions_equal_one ⟨rfl, rfl, rfl⟩ h
  generalize withFunctionsEqualOne E₀ = E at hE h
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := (hE Heads.denominator (by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads E
  have den : ∀ A : String → ℂ, A "p" = ((1 : ℚ) : ℂ) → _ := fun A hA => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hD (A := A) (m := "p") (q := 1) hA
  read_rule at den
  obtain ⟨d1, d2⟩ := den (fun _ => 1) (by simp)
  simp only [Rat.den_one, Nat.cast_one] at d2
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_) h
  · simp only [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨trivial, 1, by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
    all_goals exact .inl ⟨trivial, 0, by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution]
    read_rule
    simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample]
    exact ⟨⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩, .inr ⟨one_ne_zero, 0, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 1 = z := fun z => Complex.cpow_one z
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, d2, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    simp only [show rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.x = "x" from rfl] at h1
    read_rule at h1
    simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, d2] at h1
    refine not_powDefined_neg_half (E := E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

theorem rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase_not_holds_with_principal_values : ¬rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.HoldsWithPrincipalValuesWithHeads rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E₀, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hE := admits_withFunctionsEqualOne hE
  generalize withFunctionsEqualOne E₀ = E at hE
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := (hE Heads.denominator (by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads E
  have den : ∀ A : String → ℂ, A "p" = ((1 : ℚ) : ℂ) → _ := fun A hA => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hD (A := A) (m := "p") (q := 1) hA
  read_rule at den
  obtain ⟨d1, d2⟩ := den (fun _ => 1) (by simp)
  simp only [Rat.den_one, Nat.cast_one] at d2
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample (by constants_off_cuts [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution]) (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_)
  · simp only [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨trivial, 1, by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
    all_goals exact .inl ⟨trivial, 0, by simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitution]
    read_rule
    simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample]
    exact ⟨⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩, .inr ⟨one_ne_zero, 0, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 1 = z := fun z => Complex.cpow_one z
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, d2, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    read_rule at h1
    simp [rubi01_01_02_04Rule056XPowerTimesTwoQuadraticBinomialPowersSubstitutionQuotientOnCutSample, d2] at h1
    refine not_powDefined_neg_half (E := E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

end OSR.Rubi
