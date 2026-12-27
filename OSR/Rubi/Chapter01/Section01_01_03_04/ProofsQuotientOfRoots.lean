module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.QuotientOfRoots
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^n)^p (c + d x^n)^q` with `y = x^(n/k)/(a + b x^n)^(1/k)` for every exponent

The rule 1.1.3.4 #56 of Rubi 4.17.3.0 substitutes this `y` for `k = Denominator[p]`, an integer `q` and an integer `s = p + (m + 1)/n`. Its variants for every `s` and `q`:

* `PositiveVariableAndBase`: over ℝ, where `x > 0` and the base is positive, for `a > 0`, every `n ≠ 0` and every `m`. It is refuted over ℂ;
* `SmallExponents`: over ℂ where `x` and `a + b x^n` are off the negative real axis, for `a > 0`, a real `b` and every real `n ≠ 0` from -1 to 1. Over ℝ it is a
  special case of the other variant.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where every power of `y = x^(n/k)/(a + b x^n)^(1/k)` with `k = Denominator[p]` splits, and `(a/w (c + d x^n))^q` does. -/
theorem rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "p") → P.powDefined (env "c" + env "d" * P.pow v (env "n")) (env "q") →
        (P.powDefined (env "a" * (env "a" + env "b" * P.pow v (env "n"))⁻¹) (env "q") ∧ P.powDefined (env "a" * (env "a" + env "b" * P.pow v (env "n"))⁻¹ * (env "c" + env "d" * P.pow v (env "n"))) (env "q") ∧
          P.pow (env "a" * (env "a" + env "b" * P.pow v (env "n"))⁻¹ * (env "c" + env "d" * P.pow v (env "n"))) (env "q") = P.pow (env "a" * (env "a" + env "b" * P.pow v (env "n"))⁻¹) (env "q") * P.pow (env "c" + env "d" * P.pow v (env "n")) (env "q")) ∧
        ∀ k : ℕ, k ≠ 0 → P.powDefined v (env "n" * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a" + env "b" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧
          IsQuotientOfRootsAt P (env "a") (env "a" + env "b" * P.pow v (env "n")) (env "n") k (env "m") (env "p" + (env "m" + 1) * (env "n")⁻¹) v
            (P.pow v (env "n" * (k : 𝕜)⁻¹) * (P.pow (env "a" + env "b" * P.pow v (env "n")) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" (.rat (.var "p") :: .ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  have hs := hs env hc.2.2
  simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "q" = q, env "n" = n at hc hs hF den ⊢
  obtain ⟨⟨q₀, hq⟩, n0, -⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  simp only [d1, d2, one_mul, mul_one, true_and] at hF ⊢
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have hs := fun v hv h1 h2 h3 h4 => (hs n0 v hv h1 h2 h3 h4).imp id fun h => h q₀.den q₀.den_ne_zero
  generalize (q₀.den : 𝕜) = κ at k0 hs ⊢
  have x1 : κ * (m + 1) * n⁻¹ + -1 = κ * ((m + 1) * n⁻¹) + -1 := by ring
  have x2 : p + q + (m + 1) * n⁻¹ + 1 = p + (m + 1) * n⁻¹ + q + 1 := by ring
  rw [x1, x2]
  refine ⟨κ * P.pow a (p + (m + 1) * n⁻¹) * n⁻¹, fun v => n * κ⁻¹ * a * (P.pow v (n * κ⁻¹) * (P.pow (a + b * P.pow v n) κ⁻¹)⁻¹) * v⁻¹ * (a + b * P.pow v n)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h0 : P.powDefined v m := by simp only [hv]
  have h1 : P.powDefined v n := by simp only [hv]
  have h2 : P.powDefined (a + b * P.pow v n) p := by simp only [hv]
  have h3 : P.powDefined (c + d * P.pow v n) q := by simp only [hv]
  obtain ⟨⟨u1, u2⟩, g1, g2, h⟩ := hs v hv.2 h1 h0 h2 h3
  have v0 := L.pow.ne_zero _ _ h1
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

/-- Over ℝ for `a > 0`, where `x > 0` and `a + b x^n > 0`: every `n ≠ 0`, every `m` and every rational `p`. For a `q` that is no integer, `c > 0`, or `d > 0` and `b ≥ 0`. -/
def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase : CalculusRule := { rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariableAndBase"
  conditions := [.rat (.var "p"),
    .ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))),
    .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.ge (.var "b") (.int 0)))]
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.4 #56: every m, n and q for a > 0 where x and the base are positive" }

/-- The heads `rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- For `a > 0`, a real `b`, every real `n ≠ 0` from -1 to 1, every `m` and every rational `p`: over ℂ where `x` and `a + b x^n` are off the negative real axis, over ℝ where both are positive. For a `q` that is no integer, `c > 0` and a real `d`. -/
def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.id ++ "SmallExponents"
  conditions := [.rat (.var "p"),
    .ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n"),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "q")) (.or (.ge (.var "d") (.int 0)) (.ge (.int 0) (.var "d")))]
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  offCutComplex := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.4 #56: every n from -1 to 1 for a > 0 and a real b" }

/-- The heads `rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase_holds_real : rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc ⟨t, ht⟩
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution] at hc ht ⊢
    read_rule at hc
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      have h := ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds).2
      read_rule at h
      by_contra h0
      push Not at h0
      exact L.pow.ne_zero _ _ h.2 (by rw [h0.1, h0.2, zero_mul, add_zero])
    obtain ⟨s, h⟩ : ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < env "a" + env "b" * v ^ env "n" ∧ (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * v ^ env "n") (env "q") := by
      by_cases hq : ∃ k : ℤ, env "q" = k
      · obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos_and_ne (b := env "b") hc.2.1 (.inl hc.2.2.1) hcd
        exact ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, .inr ⟨h3, hq⟩⟩⟩
      · obtain ⟨s, -, h⟩ := exists_pos_of_real_binomials_pos (b := env "b") (c := env "c") (d := env "d") hc.2.1 hc.2.2.1 ((hc.2.2.2.1.resolve_left hq).elim .inl fun h1 => (hc.2.2.2.2.resolve_left hq).imp id fun h2 => ⟨h1, h2.elim le_of_lt ge_of_eq⟩)
        exact ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, .inl h3⟩⟩
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, .inl h2⟩, .inl h1, h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0), .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))), .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.ge (.var "b") (.int 0)))])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ h4 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      obtain ⟨hv, hW⟩ := hw
      have hU := mul_pos hc.1 (inv_pos.2 hW)
      exact ⟨⟨.inl hU, powDefined_mul_real_of_pos hU h4⟩, fun k k0 => ⟨.inl hv, .inl hW, isQuotientOfRootsAt_real (Nat.cast_ne_zero.2 k0) n0 hv hW hc.1⟩⟩

theorem rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_real : rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc ⟨t, ht⟩
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution] at hc ht ⊢
    read_rule at hc
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      have h := ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds).2
      read_rule at h
      by_contra h0
      push Not at h0
      exact L.pow.ne_zero _ _ h.2 (by rw [h0.1, h0.2, zero_mul, add_zero])
    obtain ⟨s, h⟩ : ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < env "a" + env "b" * v ^ env "n" ∧ (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * v ^ env "n") (env "q") := by
      by_cases hq : ∃ k : ℤ, env "q" = k
      · obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos_and_ne (b := env "b") hc.2.1 (.inl hc.2.2.1) hcd
        exact ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, .inr ⟨h3, hq⟩⟩⟩
      · obtain ⟨s, -, h⟩ := exists_pos_of_real_binomials_pos (b := env "b") (c := env "c") (d := env "d") hc.2.1 hc.2.2.1 (.inl (hc.2.2.2.2.2.2.1.resolve_left hq))
        exact ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, .inl h3⟩⟩
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, .inl h2⟩, .inl h1, h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n"), .or (.int (.var "q")) (.gt (.var "c") (.int 0)), .or (.int (.var "q")) (.or (.ge (.var "d") (.int 0)) (.ge (.int 0) (.var "d")))])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ h4 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      obtain ⟨hv, hW⟩ := hw
      have hU := mul_pos hc.1 (inv_pos.2 hW)
      exact ⟨⟨.inl hU, powDefined_mul_real_of_pos hU h4⟩, fun k k0 => ⟨.inl hv, .inl hW, isQuotientOfRootsAt_real (Nat.cast_ne_zero.2 k0) n0 hv hW hc.1⟩⟩

theorem rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · refine BranchCutsAreThin.cons (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_) (branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_)
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.1, mem_slitPlane_of_pos hc.2.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n"), .or (.int (.var "q")) (.gt (.var "c") (.int 0)), .or (.int (.var "q")) (.or (.ge (.var "d") (.int 0)) (.ge (.int 0) (.var "d")))])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => ρ "x" ∈ Complex.slitPlane ∧ ρ "a" + ρ "b" * ρ "x" ^ ρ "n" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ h4 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : v ∈ Complex.slitPlane ∧ env "a" + env "b" * v ^ env "n" ∈ Complex.slitPlane := by simpa using hw
      have h := fun (s : ℂ) (k : ℕ) (k0 : k ≠ 0) => isQuotientOfRootsAt_complex_of_conditions (E := E) (m := env "m") (s := s) k0 n0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hw.1 hw.2
      exact ⟨⟨(h (env "q") 1 one_ne_zero).ratio, powDefined_mul_complex_of_conditions hc.1 hc.2.1 hw.2 h4 hc.2.2.2.2.1 hc.2.2.2.2.2⟩,
        fun k k0 => ⟨.inl hw.1, .inl hw.2, h _ k k0⟩⟩

/-- The values for the counterexample over ℂ: `n = 2`, `m = d = q = 0`, and the others are 1. -/
def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample : String → ℂ := fun v => if v = "n" then 2 else if v = "m" ∨ v = "d" ∨ v = "q" then 0 else 1

/-- Over ℂ at `a = b = c = p = 1`, `n = 2`, `m = d = q = 0`, `x = i/2`: the integrand is `3/4`, but `y = x^2/(1 + x^2) = -1/3`, and `y^(-1/2)` has no value. -/
theorem rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase_not_holds_complex : ¬rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E₀, hE, h⟩ := exists_substitutionHolds_complex_with_functions_equal_one ⟨rfl, rfl, rfl⟩ h
  generalize withFunctionsEqualOne E₀ = E at hE h
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := (hE Heads.denominator (by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads E
  have den : ∀ A : String → ℂ, A "p" = ((1 : ℚ) : ℂ) → _ := fun A hA => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hD (A := A) (m := "p") (q := 1) hA
  read_rule at den
  obtain ⟨d1, d2⟩ := den (fun _ => 1) (by simp)
  simp only [Rat.den_one, Nat.cast_one] at d2
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_) h
  · simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, 1, by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
    all_goals exact .inl ⟨trivial, 0, by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, e2]
    exact ⟨⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h1, 2, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩, .inr ⟨h1, 2, by simp⟩, .inr ⟨one_ne_zero, 0, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 1 = z := fun z => Complex.cpow_one z
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, d2, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    simp only [show rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.x = "x" from rfl] at h1
    read_rule at h1
    simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, d2] at h1
    refine not_powDefined_neg_half (E := E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

theorem rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase_not_holds_with_principal_values : ¬rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.HoldsWithPrincipalValuesWithHeads rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E₀, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hE := admits_withFunctionsEqualOne hE
  generalize withFunctionsEqualOne E₀ = E at hE
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := (hE Heads.denominator (by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads E
  have den : ∀ A : String → ℂ, A "p" = ((1 : ℚ) : ℂ) → _ := fun A hA => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hD (A := A) (m := "p") (q := 1) hA
  read_rule at den
  obtain ⟨d1, d2⟩ := den (fun _ => 1) (by simp)
  simp only [Rat.den_one, Nat.cast_one] at d2
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample (by constants_off_cuts [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution]) (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_)
  · simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, 1, by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
    all_goals exact .inl ⟨trivial, 0, by simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBase, rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, e2]
    exact ⟨⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h1, 2, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩, .inr ⟨h1, 2, by simp⟩, .inr ⟨one_ne_zero, 0, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 1 = z := fun z => Complex.cpow_one z
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, d2, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    read_rule at h1
    simp [rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, d2] at h1
    refine not_powDefined_neg_half (E := E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

end OSR.Rubi
