module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules001To033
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

private theorem unit_order_holds_33 {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v 2) (env "p") → ∀ k : ℕ, k = 1 → P.powDefined v (2 * (k : 𝕜)⁻¹) ∧ P.powDefined (env "a" + env "b" * P.pow v 2) (k : 𝕜)⁻¹ ∧
        IsQuotientOfRootsAt P (env "a") (env "a" + env "b" * P.pow v 2) 2 k (env "m") (env "p" + (env "m" + 1) * 2⁻¹) v
          (P.pow v (2 * (k : 𝕜)⁻¹) * (P.pow (env "a" + env "b" * P.pow v 2) (k : 𝕜)⁻¹)⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" ((.eq (.fn "k" (.args [(.var "p")])) (.int 1)) :: cs) F' rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  have sq : ∀ u : 𝕜, u ^ 2 = P.pow u 2 := fun u => by simpa using (L.pow.pow_int u 2).symm
  simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b at hc hs hF ⊢
  obtain ⟨⟨k1, k2⟩, _⟩ := hc
  simp only [k1, k2, sq, one_mul, mul_one, true_and] at hF ⊢
  have n0 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have k0 : (1 : 𝕜) ≠ 0 := one_ne_zero
  have hs := fun v hv h1 h2 => hs v hv h1 h2 1 rfl
  simp only [Nat.cast_one] at hs
  let κ : 𝕜 := 1
  change κ ≠ 0 at k0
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
  simp only [κ, one_mul] at t2
  have t3 := h.coeff
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, by simp [κ]⟩, ?_, by simpa only [κ, one_mul] using j3⟩
  all_goals simp only [κ, one_mul, g1, g2, h1, R0, Z0, a0, v0, W0, n0, k0, j1, j2, t1, t2, t3, mul_eq_zero, inv_eq_zero, ne_eq, not_false_eq_true, and_self, or_true, or_self, true_and, and_true]

/-- Unit auxiliary order does not require a rational source exponent. -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder : CalculusRule := { rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.id ++ "AtUnitAuxiliaryOrder"
  legacyId := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.legacyId
  offCutReal := [.var "x",
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]
  conditions := [.eq (.fn "k" (.args [(.var "p")])) (.int 1),
    .gt (.var "a") (.int 0)] }

def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder_holds_real : rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution] at hc ⊢
    read_rule at hc
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos (n := 2) two_ne_zero (b := env "b") (.inl hc.2)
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
    refine unit_order_holds_33 L (cs := [.gt (.var "a") (.int 0)])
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
      exact ⟨.inl hw.1, .inl hw.2, isQuotientOfRootsAt_real (by subst k; norm_num) two_ne_zero hw.1 hw.2 hc⟩

/-- For `m = 1` and `b = 0`, the transformed monomial has order zero.
The quotient thus needs no fractional power of the new coordinate. -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase : CalculusRule := { rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution with
  id := "integration.rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase"
  legacyId := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.legacyId
  offCutComplex := [.var "x"]
  conditions := [.eq (.fn "k" (.args [(.var "p")])) (.int 1),
    .gt (.var "a") (.int 0), .eq (.var "b") (.int 0), .eq (.var "m") (.int 1)] }

def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase_holds_complex :
    rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env _ t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine unit_order_holds_33 L (cs := [.gt (.var "a") (.int 0), .eq (.var "b") (.int 0), .eq (.var "m") (.int 1)])
      (F' := undefinedOnBranchCutsOf rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc v hw _ _ k hk => ?_
    · have h := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h.2 (.var "x") (by simp)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · subst k
      read_rule at hc
      obtain ⟨ha, hb, hm⟩ := hc
      have hv : v ∈ Complex.slitPlane := hw
      have hA := mem_slitPlane_of_pos ha
      have a0 := Complex.slitPlane_ne_zero hA
      have v0 := Complex.slitPlane_ne_zero hv
      simp only [hb, hm, zero_mul, add_zero, Nat.cast_one, inv_one, mul_one]
      refine ⟨.inl hv, .inl hA, ?_⟩
      have e' : ((1 : ℂ) + 1) * 2⁻¹ = 1 := by norm_num
      have Lp := L.pow
      let P := PowerExtension.complexWithHeads E
      let y := P.pow v 2 * (P.pow (env "a") 1)⁻¹
      have y0 : y ≠ 0 := by
        dsimp only [y]
        rw [show P.pow (env "a") 1 = env "a" from Complex.cpow_one _]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl v0)) (inv_ne_zero a0)
      have hy0 := Lp.int_defined y 0 y0
      have hy1 := Lp.int_defined y 1 y0
      have h1 : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
      refine ⟨⟨by simpa using hy1, ?_⟩, ⟨?_, ?_⟩, .inl hA, ?_, .inl hA, .inl hA, ?_⟩
      · change y ^ (1 : ℂ) = _
        simp [y, P, PowerExtension.complexWithHeads, Complex.cpow_one]
      · change P.powDefined y ((1 : ℂ) * ((1 + 1) * 2⁻¹) + -1)
        rw [e']
        rw [show (1 : ℂ) * 1 + -1 = 0 by norm_num]
        simpa using hy0
      · change y ^ ((1 : ℂ) * ((1 + 1) * 2⁻¹) + -1) * y = _
        rw [e']
        rw [show (1 : ℂ) * 1 + -1 = 0 by norm_num, Complex.cpow_zero, one_mul]
        simp [y, P, PowerExtension.complexWithHeads, Complex.cpow_one, Complex.cpow_two, pow_two]
      · rw [mul_inv_cancel₀ a0]
        exact .inl h1
      · rw [mul_inv_cancel₀ a0]
        change (1 : ℂ) ^ _ * _ = _
        simp [Complex.one_cpow]

/-- A unit auxiliary order when the exponent is one half (whose denominator is two). -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder_instance_real :
    let E := functionsEqualOne ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "p" then 1 / 2 else if k = "b" ∨ k = "b1" ∨ k = "b2" then 0 else 1
    (∀ c ∈ rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder.body := by
  norm_num [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAtUnitAuxiliaryOrder, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, functionsEqualOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_two, Real.rpow_natCast,
    intValue?_eq_some_iff]

/-- A unit auxiliary order when the exponent is one half (whose denominator is two). -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase_instance_complex :
    let E := functionsEqualOne ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "p" then 1 / 2 else if k = "b" ∨ k = "b1" ∨ k = "b2" then 0 else 1
    (∀ c ∈ rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase.body := by
  norm_num [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionWithLinearWeightAndConstantBase, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, functionsEqualOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_two, Real.rpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
