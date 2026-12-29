module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.QuotientOfRoots
import OSR.Toolkit.SubstitutionDomain

/-!
# Quotient substitutions with a written auxiliary order equal to one

The auxiliary order appears in an inverse, but the change of variable does
not need it to equal the denominator of a rational exponent. At unit order
there is no root to take in the quotient, and the existing local power laws
for the transformed integrand apply independently of rationality of `p`.
The written conditions keep the source and substitution on their charts.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

private theorem unit_order_holds_107 {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "p") → ∀ k : ℕ, k ≠ 0 → P.powDefined v (env "n" * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a" + env "b" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧
        IsQuotientOfRootsAt P (env "a") (env "a" + env "b" * P.pow v (env "n")) (env "n") k (env "m") (env "p" + (env "m" + 1) * (env "n")⁻¹) v
          (P.pow v (env "n" * (k : 𝕜)⁻¹) * (P.pow (env "a" + env "b" * P.pow v (env "n")) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" ((.eq (.fn "k" (.args [(.var "p")])) (.int 1)) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "n" = n at hc hs hF ⊢
  obtain ⟨⟨k1, k2⟩, n0, _⟩ := hc
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have k0 : (1 : 𝕜) ≠ 0 := one_ne_zero
  have hs := fun v hv h1 h2 h3 => hs n0 v hv h1 h2 h3 1 one_ne_zero
  simp only [Nat.cast_one] at hs
  let κ : 𝕜 := 1
  change κ ≠ 0 at k0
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
  simp only [κ, one_mul] at t2
  have t3 := h.coeff
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, by simp [κ]⟩, ?_, by simpa only [κ, one_mul] using j3⟩
  all_goals simp only [κ, one_mul, g1, g2, h1, R0, Z0, a0, v0, W0, n0, k0, j1, j2, t1, t2, t3, mul_eq_zero, inv_eq_zero, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true]

/-- Unit auxiliary order does not require a rational source exponent. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder : CalculusRule := { rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.id ++ "AtUnitAuxiliaryOrder"
  legacyId := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.legacyId
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  offCutComplex := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  conditions := [.eq (.fn "k" (.args [(.var "p")])) (.int 1),
    .ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")] }

def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads : List HeadSemantics := []

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder_holds_real : rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.2.1 (b := env "b") (.inl hc.2.2.1)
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
    refine unit_order_holds_107 L (cs := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")])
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

theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder_holds_complex : rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine BranchCutsAreThin.cons (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_) (branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_)
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.1, mem_slitPlane_of_pos hc.2.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine unit_order_holds_107 L (cs := [.gt (.var "a") (.int 0), .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")])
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

private theorem unit_order_holds_108 {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → env "a2" * env "b1" + env "a1" * env "b2" = 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      (env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n")) = env "a1" * env "a2" + env "b1" * env "b2" * P.pow v (2 * env "n") ∧ P.pow v (2 * env "n") = P.pow v (env "n") * P.pow v (env "n") ∧
      P.powDefined ((env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n"))) (env "p") ∧ P.pow (env "a1" + env "b1" * P.pow v (env "n")) (env "p") * P.pow (env "a2" + env "b2" * P.pow v (env "n")) (env "p") = P.pow ((env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n"))) (env "p") ∧
      ∀ k : ℕ, k ≠ 0 → P.powDefined v (2 * env "n" * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a1" + env "b1" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧ P.powDefined (env "a2" + env "b2" * P.pow v (env "n")) (k : 𝕜)⁻¹ ∧
        IsQuotientOfRootsAt P (env "a1" * env "a2") ((env "a1" + env "b1" * P.pow v (env "n")) * (env "a2" + env "b2" * P.pow v (env "n"))) (2 * env "n") k (env "m") (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) v
          (P.pow v (2 * env "n" * (k : 𝕜)⁻¹) * (P.pow (env "a1" + env "b1" * P.pow v (env "n")) (k : 𝕜)⁻¹ * P.pow (env "a2" + env "b2" * P.pow v (env "n")) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" ((.eq (.fn "k" (.args [(.var "p")])) (.int 1)) :: .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2.2
  simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "p" = p, env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n at hc hs hF ⊢
  obtain ⟨⟨k1, k2⟩, hab, n0, _⟩ := hc
  simp only [k1, k2, one_mul, mul_one, true_and] at hF ⊢
  have k0 : (1 : 𝕜) ≠ 0 := one_ne_zero
  have N0 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n0
  have hs := fun v hv h1 h2 => (hs n0 hab v hv h1 h2).imp id (And.imp id (And.imp id (And.imp id fun h => h 1 one_ne_zero)))
  simp only [Nat.cast_one] at hs
  let κ : 𝕜 := 1
  change κ ≠ 0 at k0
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
  simp only [κ, one_mul] at t2
  have t3 := h.coeff
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, by simp [κ]⟩, ?_, by simpa only [κ, one_mul] using j3⟩
  all_goals simp only [κ, one_mul, g1, g2, g3, h1, R1, R2, R0, Z0, a0, v0, W0, N0, n0, k0, j1, j2, t1, t2, t3, inv_eq_zero, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true, mul_ne_zero_iff, inv_ne_zero, mul_ne_zero]

/-- Unit auxiliary order does not require a rational source exponent. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder : CalculusRule := { rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.id ++ "AtUnitAuxiliaryOrder"
  legacyId := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.legacyId
  offCutReal := [.var "x",
    (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  offCutComplex := [.var "x",
    (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  conditions := [.eq (.fn "k" (.args [(.var "p")])) (.int 1),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "a1") (.int 0),
    .gt (.var "a2") (.int 0),
    .or (.ge (.var "b1") (.int 0)) (.ge (.int 0) (.var "b1")),
    .ge (.app2 .mul (.int 2) (.var "n")) (.int (-1)),
    .ge (.int 1) (.app2 .mul (.int 2) (.var "n"))] }

def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.heads : List HeadSemantics := []

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder_holds_real : rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_two_real_binomials_pos hc.2.1 hc.2.2.1 hc.2.2.2.1.ne' hc.2.2.2.2.1.ne' (.inl hc.2.2.2.1) (.inl hc.2.2.2.2.1)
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
    refine unit_order_holds_108 L (cs := [.gt (.var "a1") (.int 0), .gt (.var "a2") (.int 0), .or (.ge (.var "b1") (.int 0)) (.ge (.int 0) (.var "b1")), .ge (.app2 .mul (.int 2) (.var "n")) (.int (-1)), .ge (.int 1) (.app2 .mul (.int 2) (.var "n"))])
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

theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder_holds_complex : rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine BranchCutsAreThin.cons (BranchCutsAreThin.cons (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_)
      (branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_)) (branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_)
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.2.1, mem_slitPlane_of_pos hc.2.2.2.2.1⟩
    · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution] at hc
      read_rule at hc
      exact ⟨hc.2.2.1, mem_slitPlane_of_pos hc.2.2.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine unit_order_holds_108 L (cs := [.gt (.var "a1") (.int 0), .gt (.var "a2") (.int 0), .or (.ge (.var "b1") (.int 0)) (.ge (.int 0) (.var "b1")), .ge (.app2 .mul (.int 2) (.var "n")) (.int (-1)), .ge (.int 1) (.app2 .mul (.int 2) (.var "n"))])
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

/-- A unit auxiliary order when the exponent is one half (whose denominator is two). -/
theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder_instance_real :
    let E := functionsEqualOne ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "p" then 1 / 2 else if k = "b" ∨ k = "b1" ∨ k = "b2" then 0 else 1
    (∀ c ∈ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.body := by
  norm_num [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, functionsEqualOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_two, Real.rpow_natCast,
    intValue?_eq_some_iff]

/-- A unit auxiliary order when the exponent is one half (whose denominator is two). -/
theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder_instance_complex :
    let E := functionsEqualOne ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "p" then 1 / 2 else if k = "b" ∨ k = "b1" ∨ k = "b2" then 0 else 1
    (∀ c ∈ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder.body := by
  norm_num [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, functionsEqualOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_two, Real.rpow_natCast,
    intValue?_eq_some_iff]

/-- A unit auxiliary order when the exponent is one half (whose denominator is two). -/
theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder_instance_real :
    let E := functionsEqualOne ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "p" then 1 / 2 else if k = "b" ∨ k = "b1" ∨ k = "b2" then 0 else if k = "n" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.body := by
  norm_num [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, functionsEqualOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_two, Real.rpow_natCast,
    intValue?_eq_some_iff]

/-- A unit auxiliary order when the exponent is one half (whose denominator is two). -/
theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder_instance_complex :
    let E := functionsEqualOne ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "p" then 1 / 2 else if k = "b" ∨ k = "b1" ∨ k = "b2" then 0 else if k = "n" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder.body := by
  norm_num [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAtUnitAuxiliaryOrder, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, functionsEqualOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_two, Real.rpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
