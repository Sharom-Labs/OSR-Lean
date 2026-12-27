module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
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
# `x^m (a + b x^n)^p` with `y = x^(n/k)/(a + b x^n)^(1/k)` for every exponent

RUBI's unreleased rule 1.1.3.2 #107 substitutes this `y` for `k = Denominator[p]` and an integer `s = p + (m + 1)/n`. Its variants for every `s`:

* `PositiveVariableAndBase`: over ℝ, where `x > 0` and the base is positive, for `a > 0`, every `n ≠ 0` and every `m`. It is refuted over ℂ;
* `SmallExponents`: over ℂ where `x` and `a + b x^n` are off the negative real axis, for `a > 0`, a real `b` and every real `n ≠ 0` from -1 to 1. Over ℝ it is a
  special case of the other variant.

Unreleased #108 does the same for `x^m (a₁ + b₁ x^n)^p (a₂ + b₂ x^n)^p` with `a₂ b₁ + a₁ b₂ = 0`. `PositiveVariableAndBases` is its variant over ℝ, where `x` and
both bases are positive, for `a₁, a₂ > 0`. `SmallExponents` is the one over ℂ, for a real `b₁` and every real `n ≠ 0` from -1/2 to 1/2.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule with `k = Denominator[p]` for an integrand that may leave points out, where every power of `y = x^(n/k)/(a + b x^n)^(1/k)` splits. -/
theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_quotient_of_roots {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "p") → ∀ k : ℕ, k ≠ 0 → P.powDefined v (env "n" * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a" + env "b" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧
        IsQuotientOfRootsAt P (env "a") (env "a" + env "b" * P.pow v (env "n")) (env "n") k (env "m") (env "p" + (env "m" + 1) * (env "n")⁻¹) v
          (P.pow v (env "n" * (k : 𝕜)⁻¹) * (P.pow (env "a" + env "b" * P.pow v (env "n")) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" (.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))) ::
      .rat (.var "p") :: .ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  have hs := hs env hc.2.2.2
  simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "n" = n at hc hs hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, n0, -⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have hs := fun v hv h1 h2 h3 => hs n0 v hv h1 h2 h3 q₀.den q₀.den_ne_zero
  generalize (q₀.den : 𝕜) = κ at k0 hs ⊢
  refine ⟨κ * P.pow a (p + (m + 1) * n⁻¹) * n⁻¹, fun v => n * κ⁻¹ * a * (P.pow v (n * κ⁻¹) * (P.pow (a + b * P.pow v n) κ⁻¹)⁻¹) * v⁻¹ * (a + b * P.pow v n)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨⟨h0, h1, h2⟩, hq'⟩
  obtain ⟨g1, g2, h⟩ := hs v hq' h1 h0 h2
  have v0 := L.pow.ne_zero _ _ h1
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

/-- Over ℝ for `a > 0`, where `x > 0` and `a + b x^n > 0`: every `n ≠ 0`, every `m` and every rational `p`. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase : CalculusRule := { rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.id ++ "PositiveVariableAndBase"
  conditions := [.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .rat (.var "p"),
    .ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0)]
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "RUBI 1.1.3.2 #107: every m and n for a > 0 where x and the base are positive" }

/-- The heads `rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- For `a > 0`, a real `b`, every real `n ≠ 0` from -1 to 1, every `m` and every rational `p`: over ℂ where `x` and `a + b x^n` are off the negative real axis, over ℝ where both are positive. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .rat (.var "p"),
    .ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  offCutComplex := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "RUBI 1.1.3.2 #107: every n from -1 to 1 for a > 0 and a real b" }

/-- The heads `rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase_holds_real : rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.2.2.1 (b := env "b") (.inl hc.2.2.2)
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, .inl h2⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0)])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ k k0 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      exact ⟨.inl hw.1, .inl hw.2, isQuotientOfRootsAt_real (Nat.cast_ne_zero.2 k0) n0 hw.1 hw.2 hc⟩

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.2.2.1 (b := env "b") (.inl hc.2.2.2.1)
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, .inl h2⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ k k0 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      exact ⟨.inl hw.1, .inl hw.2, isQuotientOfRootsAt_real (Nat.cast_ne_zero.2 k0) n0 hw.1 hw.2 hc.1⟩

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · refine BranchCutsAreThin.cons (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_) (branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_)
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.2.1, mem_slitPlane_of_pos hc.2.2.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionSmallExponents.heads]) _ rfl) (cs := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body [.var "x", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => ρ "x" ∈ Complex.slitPlane ∧ ρ "a" + ρ "b" * ρ "x" ^ ρ "n" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ k k0 => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : v ∈ Complex.slitPlane ∧ env "a" + env "b" * v ^ env "n" ∈ Complex.slitPlane := by simpa using hw
      exact ⟨.inl hw.1, .inl hw.2, isQuotientOfRootsAt_complex_of_conditions k0 n0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hw.1 hw.2⟩

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, and the others are 1. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample : String → ℂ := fun v => if v = "n" then 2 else if v = "m" then 0 else 1

/-- Over ℂ at `a = b = p = 1`, `n = 2`, `m = 0`, `x = i/2`: the integrand is `3/4`, but `y = x^2/(1 + x^2) = -1/3`, and `y^(-1/2)` has no value. -/
theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase_not_holds_complex : ¬rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E, hE, h⟩ := exists_substitutionHolds_complex_with_functions_equal_one ⟨rfl, rfl, rfl⟩ h
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) := (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads (withFunctionsEqualOne E)
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (withFunctionsEqualOne E)) hD (A := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample) (m := "p") (q := 1)
    (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample])
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_) h
  · simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine .inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      exact Nat.cast_one.symm
    · exact ⟨trivial, 1, by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution]
    read_rule
    have e2 : (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, e2]
    exact ⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h1, 2, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E)) (Function.update rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 1 = z := fun z => Complex.cpow_one z
      have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, f1, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    simp only [show rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.x = "x" from rfl] at h1
    read_rule at h1
    have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
    simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, f1] at h1
    refine not_powDefined_neg_half (E := withFunctionsEqualOne E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase_not_holds_with_principal_values : ¬rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hE := admits_withFunctionsEqualOne hE
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) := (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads (withFunctionsEqualOne E)
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (withFunctionsEqualOne E)) hD (A := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample) (m := "p") (q := 1)
    (by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample])
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample (by constants_off_cuts [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution]) (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_)
  · simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine .inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      exact Nat.cast_one.symm
    · exact ⟨trivial, 1, by simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (Complex.I / 2) ^ 2 ≠ 0 by rw [half_I_sq]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionPositiveVariableAndBase, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution]
    read_rule
    have e2 : (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, e2]
    exact ⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h1, 2, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E)) (Function.update rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))) = ((-1 / 3 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 1 = z := fun z => Complex.cpow_one z
      have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, f1, e1, e2, half_I_sq]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    read_rule at h1
    have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
    simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionQuotientOnCutSample, f1] at h1
    refine not_powDefined_neg_half (E := withFunctionsEqualOne E) (y := -1 / 3) (by norm_num) ?_
    have h2 := h1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

/-- The rule with `k = Denominator[p]` for an integrand that may leave points out, where every power of `y = x^(2 n/k)/((a1 + b1 x^n)^(1/k) (a2 + b2 x^n)^(1/k))` splits. -/
theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → env "a2" * env "b1" + env "a1" * env "b2" = 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      (env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n")) = env "a1" * env "a2" + env "b1" * env "b2" * P.pow v (2 * env "n") ∧ P.pow v (2 * env "n") = P.pow v (env "n") * P.pow v (env "n") ∧
      P.powDefined ((env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n"))) (env "p") ∧ P.pow (env "a1" + env "b1" * P.pow v (env "n")) (env "p") * P.pow (env "a2" + env "b2" * P.pow v (env "n")) (env "p") = P.pow ((env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n"))) (env "p") ∧
      ∀ k : ℕ, k ≠ 0 → P.powDefined v (2 * env "n" * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a1" + env "b1" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧ P.powDefined (env "a2" + env "b2" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧
        IsQuotientOfRootsAt P (env "a1" * env "a2") ((env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n"))) (2 * env "n") k (env "m") (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) v
          (P.pow v (2 * env "n" * (k : 𝕜)⁻¹) * (P.pow (env "a1" + env "b1" * P.pow v (env "n")) (k : 𝕜)⁻¹ * P.pow (env "a2" + env "b2" * P.pow v (env "n")) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" (.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))) ::
      .rat (.var "p") :: .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) D (A := A) (m := "p") hq
  have hs := hs env hc.2.2.2.2
  simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n at hc hs hF den ⊢
  obtain ⟨hk, ⟨q₀, hq⟩, hab, n0, -⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  obtain ⟨k1, -, k2⟩ := hk.resolve_left (fun h => h ⟨q₀, hq⟩)
  simp only [d2] at k2
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have N0 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n0
  have hs := fun v hv h1 h2 => (hs n0 hab v hv h1 h2).imp id (And.imp id (And.imp id (And.imp id fun h => h q₀.den q₀.den_ne_zero)))
  generalize (q₀.den : 𝕜) = κ at k0 hs ⊢
  refine ⟨κ * P.pow (a1 * a2) (p + (m + 1) * (2 * n)⁻¹) * (2 * n)⁻¹, fun v => 2 * n * κ⁻¹ * (a1 * a2) * (P.pow v (2 * n * κ⁻¹) * (P.pow (a1 + b1 * P.pow v n) κ⁻¹ * P.pow (a2 + b2 * P.pow v n) κ⁻¹)⁻¹) * v⁻¹ *
    ((a1 + b1 * P.pow v n) * (a2 + b2 * P.pow v n))⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have h1 : P.powDefined v n := by simp only [hv]
  have h0 : P.powDefined v m := by simp only [hv]
  obtain ⟨e1, e2, e3, e4, g1, g2, g3, h⟩ := hs v hv.2 h1 h0
  have v0 := L.pow.ne_zero _ _ h1
  have W0 := L.pow.ne_zero _ _ e3
  have R1 := L.alg.ne_zero _ _ g2
  have R2 := L.alg.ne_zero _ _ g3
  have R0 := mul_ne_zero R1 R2
  have Z0 := L.alg.ne_zero _ _ g1
  have a0 := L.pow.ne_zero _ _ h.coeff
  obtain ⟨j1, j2, j3⟩ := L.quotient_of_roots_integrand (B := b1 * b2) rfl k0 N0 v0 e1 e3 h
  have hd := hasStrictDerivAt_quotient_of_roots (A := a1 * a2) v0 W0 R0 e1 (L.hasStrictDerivAt_root_of_power g1) (L.hasStrictDerivAt_product_of_roots hab e2 h1 g2 g3)
  rw [← mul_assoc (-1 : 𝕜)] at j1 j2 j3
  rw [← e4, ← mul_assoc] at j3
  have t1 := h.pow_κ.1
  have t2 := h.pow_e.1
  have t3 := h.coeff
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, rfl⟩, ?_, j3⟩
  all_goals simp only [g1, g2, g3, h1, R1, R2, R0, Z0, a0, v0, W0, N0, n0, k0, j1, j2, t1, t2, t3, inv_eq_zero, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true, mul_ne_zero_iff, inv_ne_zero, mul_ne_zero]

/-- Over ℝ for `a1, a2 > 0`, where `x > 0` and both bases are positive: every `n ≠ 0`, every `m` and every rational `p`. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases : CalculusRule := { rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariableAndBases"
  conditions := [.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .rat (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "a1") (.int 0),
    .gt (.var "a2") (.int 0)]
  offCutReal := [.var "x",
    (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  description := "RUBI 1.1.3.2 #108: every m and n for a1, a2 > 0 where x and both bases are positive" }

/-- The heads `rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- For `a1, a2 > 0`, a real `b1`, every real `n ≠ 0` from -1/2 to 1/2, every `m` and every rational `p`: over ℂ where `x` and both bases are off the negative real axis, over ℝ where all three are positive. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.id ++ "SmallExponents"
  conditions := [.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .rat (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "a1") (.int 0),
    .gt (.var "a2") (.int 0),
    .or (.ge (.var "b1") (.int 0)) (.ge (.int 0) (.var "b1")),
    .ge (.app2 .mul (.int 2) (.var "n")) (.int (-1)),
    .ge (.int 1) (.app2 .mul (.int 2) (.var "n"))]
  offCutReal := [.var "x",
    (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  offCutComplex := [.var "x",
    (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  description := "RUBI 1.1.3.2 #108: every n from -1/2 to 1/2 for a1, a2 > 0 and a real b1" }

/-- The heads `rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases_holds_real : rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_two_real_binomials_pos hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1.ne' hc.2.2.2.2.2.ne' (.inl hc.2.2.2.2.1) (.inl hc.2.2.2.2.2)
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, .inl h2⟩, .inl h1, .inl h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h3
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads]) _ rfl) (cs := [.gt (.var "a1") (.int 0), .gt (.var "a2") (.int 0)])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))), (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a1" + ρ "b1" * ρ "x" ^ ρ "n" ∧ 0 < ρ "a2" + ρ "b2" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 hab v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (by simp)).2
      have h4 := (h1.2 (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3 h4
      read_rule at h2 h3 h4
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3, h4⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a1" + env "b1" * v ^ env "n" ∧ 0 < env "a2" + env "b2" * v ^ env "n" := by simpa using hw
      obtain ⟨hv, h1, h2⟩ := hw
      refine ⟨mul_binomials_real hab hv, by change v ^ (2 * env "n") = _; rw [two_mul, Real.rpow_add hv]; rfl, .inl (mul_pos h1 h2), (Real.mul_rpow h1.le h2.le).symm, fun k k0 => ⟨.inl hv, .inl h1, .inl h2, ?_⟩⟩
      have h := isQuotientOfRootsAt_real (E := E) (m := env "m") (s := env "p" + (env "m" + 1) * (2 * env "n")⁻¹) (Nat.cast_ne_zero.2 k0 : (k : ℝ) ≠ 0) (mul_ne_zero two_ne_zero n0) hv (mul_pos h1 h2) (mul_pos hc.1 hc.2)
      rw [Real.mul_rpow h1.le h2.le] at h
      exact h

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_real : rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_two_real_binomials_pos hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1.ne' hc.2.2.2.2.2.1.ne' (.inl hc.2.2.2.2.1) (.inl hc.2.2.2.2.2.1)
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, .inl h2⟩, .inl h1, .inl h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simpa [DefinedWithPowers, evalWithPowers] using h1
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h3
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads]) _ rfl) (cs := [.gt (.var "a1") (.int 0), .gt (.var "a2") (.int 0), .or (.ge (.var "b1") (.int 0)) (.ge (.int 0) (.var "b1")), .ge (.app2 .mul (.int 2) (.var "n")) (.int (-1)), .ge (.int 1) (.app2 .mul (.int 2) (.var "n"))])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))), (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "x" ∧ 0 < ρ "a1" + ρ "b1" * ρ "x" ^ ρ "n" ∧ 0 < ρ "a2" + ρ "b2" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 hab v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (by simp)).2
      have h4 := (h1.2 (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3 h4
      read_rule at h2 h3 h4
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3, h4⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : 0 < v ∧ 0 < env "a1" + env "b1" * v ^ env "n" ∧ 0 < env "a2" + env "b2" * v ^ env "n" := by simpa using hw
      obtain ⟨hv, h1, h2⟩ := hw
      refine ⟨mul_binomials_real hab hv, by change v ^ (2 * env "n") = _; rw [two_mul, Real.rpow_add hv]; rfl, .inl (mul_pos h1 h2), (Real.mul_rpow h1.le h2.le).symm, fun k k0 => ⟨.inl hv, .inl h1, .inl h2, ?_⟩⟩
      have h := isQuotientOfRootsAt_real (E := E) (m := env "m") (s := env "p" + (env "m" + 1) * (2 * env "n")⁻¹) (Nat.cast_ne_zero.2 k0 : (k : ℝ) ≠ 0) (mul_ne_zero two_ne_zero n0) hv (mul_pos h1 h2) (mul_pos hc.1 hc.2.1)
      rw [Real.mul_rpow h1.le h2.le] at h
      exact h

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · refine BranchCutsAreThin.cons (BranchCutsAreThin.cons (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_)
      (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_)) (branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_)
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.2.2.1, mem_slitPlane_of_pos hc.2.2.2.2.2.1⟩
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.2.2.1, mem_slitPlane_of_pos hc.2.2.2.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_of_quotient_of_roots L (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads]) _ rfl) (cs := [.gt (.var "a1") (.int 0), .gt (.var "a2") (.int 0), .or (.ge (.var "b1") (.int 0)) (.ge (.int 0) (.var "b1")), .ge (.app2 .mul (.int 2) (.var "n")) (.int (-1)), .ge (.int 1) (.app2 .mul (.int 2) (.var "n"))])
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body [.var "x", (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))), (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))])
      (fun ρ => ρ "x" ∈ Complex.slitPlane ∧ ρ "a1" + ρ "b1" * ρ "x" ^ ρ "n" ∈ Complex.slitPlane ∧ ρ "a2" + ρ "b2" * ρ "x" ^ ρ "n" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 hab v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h1.2 (.var "x") (by simp)).2
      have h3 := (h1.2 (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (by simp)).2
      have h4 := (h1.2 (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3 h4
      read_rule at h2 h3 h4
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3, h4⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      have hw : v ∈ Complex.slitPlane ∧ env "a1" + env "b1" * v ^ env "n" ∈ Complex.slitPlane ∧ env "a2" + env "b2" * v ^ env "n" ∈ Complex.slitPlane := by simpa using hw
      obtain ⟨hv, h1, h2⟩ := hw
      obtain ⟨-, h3, h4⟩ := mul_binomials_complex (re_pos_of_lt hc.1) (re_pos_of_lt hc.2.1) (im_eq_zero_of_real hc.2.2.1) hab h1 h2
      have e2 : v ^ (2 * env "n") = v ^ env "n" * v ^ env "n" := by rw [two_mul, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hv)]
      exact ⟨by change _ = _ + _ * v ^ (2 * env "n"); rw [e2]; change (env "a1" + env "b1" * v ^ env "n") * (env "a2" + env "b2" * v ^ env "n") = _; linear_combination v ^ env "n" * hab, e2, .inl h3, (h4 _).symm,
        fun k k0 => ⟨.inl hv, .inl h1, .inl h2, isQuotientOfRootsAt_complex_of_product k0 n0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hab hv h1 h2⟩⟩

/-- The values for the counterexample over ℂ: `b2 = -1`, `m = 0`, and the others are 1. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample : String → ℂ := fun v => if v = "b2" then -1 else if v = "m" then 0 else 1

/-- Over ℂ at `a1 = b1 = a2 = n = p = 1`, `b2 = -1`, `m = 0`, `x = i/2`: the integrand is `1 - x^2 = 5/4`, but `y = x^2/(1 - x^2) = -1/5`, and `y^(-1/2)` has no value. -/
theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases_not_holds_complex : ¬rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads .complex := fun h => by
  obtain ⟨E, hE, h⟩ := exists_substitutionHolds_complex_with_functions_equal_one ⟨rfl, rfl, rfl⟩ h
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) := (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads (withFunctionsEqualOne E)
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (withFunctionsEqualOne E)) hD (A := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample) (m := "p") (q := 1)
    (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample])
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_) h
  · simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · refine .inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      exact Nat.cast_one.symm
    · exact ⟨trivial, 1, by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    all_goals
      simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v) (Complex.I / 2) := by fun_prop
    have k2 : ContinuousAt (fun v : ℂ => 1 + -v) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (fun h => by simpa using congrArg Complex.re h : (1 : ℂ) + Complex.I / 2 ≠ 0),
      k2.eventually_ne (fun h => by simpa using congrArg Complex.re h : (1 : ℂ) + -(Complex.I / 2) ≠ 0)] with v h1 h2 h3
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have e1 : (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow v 1 = v := Complex.cpow_one v
    simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, e1]
    exact ⟨⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h1, 1, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩, .inr ⟨h1, 1, by simp⟩, .inr ⟨h3, 1, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E)) (Function.update rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1)))))
          (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1)))))) (.int (-1)))) = ((-1 / 5 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 1 = z := fun z => Complex.cpow_one z
      have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
      have e3 : ((1 : ℂ) + Complex.I / 2) * (1 + -1 * (Complex.I / 2)) = 5 / 4 := by linear_combination (-1 : ℂ) * half_I_sq
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, f1, e1, e2, half_I_sq, e3, one_mul, mul_one, inv_one, Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ite_true, ite_false, reduceIte]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    simp only [show rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.x = "x" from rfl] at h1
    read_rule at h1
    have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
    simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, f1] at h1
    refine not_powDefined_neg_half (E := withFunctionsEqualOne E) (y := -1 / 5) (by norm_num) ?_
    have h2 := h1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases_not_holds_with_principal_values : ¬rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hE := admits_withFunctionsEqualOne hE
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) := (hE Heads.denominator (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases.heads]) _ rfl)
  have L := InterpretationLaws.complexWithHeads (withFunctionsEqualOne E)
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (withFunctionsEqualOne E)) hD (A := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample) (m := "p") (q := 1)
    (by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample])
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample (by constants_off_cuts [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution]) (Complex.I / 2) (fun k hk => ?_) ?_ (fun h1 => ?_)
  · simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · refine .inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      exact Nat.cast_one.symm
    · exact ⟨trivial, 1, by simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, evalWithPowers]⟩
    · simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    all_goals
      simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v) (Complex.I / 2) := by fun_prop
    have k2 : ContinuousAt (fun v : ℂ => 1 + -v) (Complex.I / 2) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show Complex.I / 2 ≠ 0 by simp), k1.eventually_ne (fun h => by simpa using congrArg Complex.re h : (1 : ℂ) + Complex.I / 2 ≠ 0),
      k2.eventually_ne (fun h => by simpa using congrArg Complex.re h : (1 : ℂ) + -(Complex.I / 2) ≠ 0)] with v h1 h2 h3
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionPositiveVariableAndBases, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have e1 : (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow v 1 = v := Complex.cpow_one v
    simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, e1]
    exact ⟨⟨.inr ⟨h1, 0, by simp⟩, .inr ⟨h1, 1, by simp⟩, .inr ⟨h2, 1, by simp⟩⟩, .inr ⟨h1, 1, by simp⟩, .inr ⟨h3, 1, by simp⟩⟩
  · have hg : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E)) (Function.update rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample "x" (Complex.I / 2))
        (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1)))))
          (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1)))))) (.int (-1)))) = ((-1 / 5 : ℝ) : ℂ) := by
      have e2 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 2 = z ^ 2 := fun z => Complex.cpow_ofNat z 2
      have e1 : ∀ z : ℂ, (PowerExtension.complexWithHeads (withFunctionsEqualOne E)).pow z 1 = z := fun z => Complex.cpow_one z
      have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
      have e3 : ((1 : ℂ) + Complex.I / 2) * (1 + -1 * (Complex.I / 2)) = 5 / 4 := by linear_combination (-1 : ℂ) * half_I_sq
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, f1, e1, e2, half_I_sq, e3, one_mul, mul_one, inv_one, Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ite_true, ite_false, reduceIte]
      norm_num
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hg ▸ h1)
    read_rule at h1
    have f1 : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)).ext.fn n xs = 1 := fun _ _ => rfl
    simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionQuotientOnCutSample, f1] at h1
    refine not_powDefined_neg_half (E := withFunctionsEqualOne E) (y := -1 / 5) (by norm_num) ?_
    have h2 := h1.1.2
    rw [show (2 : ℂ)⁻¹ + -1 = -(2 : ℂ)⁻¹ by norm_num] at h2
    simpa using h2

end OSR.Rubi
