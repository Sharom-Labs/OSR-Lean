module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.1.7: sine substitution with arbitrary integer weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Integer weights scale by any nonzero coordinate scale; parity is immaterial. -/
def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower : CalculusRule := { rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.var "m"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.heads := rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.conditions rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.conditions F' rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.result
      rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.integrals rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  change TermIsDefined I P (Function.update env "x" x) rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body at hF
  slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower] at hc hz ⊢
  slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, rfl⟩ : ∃ j : ℤ, m = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.sin (e + f * x)) ((↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.sin (e + f * x)) ((↑j0)) = (I.sin (e + f * x)) ^ ((j0) : ℤ) := L.pow.pow_int _ _
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have hf : f ≠ 0 := by assumption
  have hs : I.sin (e + f * x) ≠ 0 := n1
  have hδ : I.ext.fn "ff" [e, f] ≠ 0 := by assumption
  have hc : I.cos (e + f * x) ≠ 0 := fun h => zn1 (by rw [h, zero_pow two_ne_zero])
  have hy := mul_ne_zero hs (inv_ne_zero hδ)
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 =
      a + b * I.sin (e + f * x) ^ 2 := by field_simp
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 =
      I.cos (e + f * x) ^ 2 := by
    rw [mul_assoc (-1), show I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 =
      I.sin (e + f * x) ^ 2 by field_simp]
    linear_combination -q0
  have i1 : P.powDefined (I.ext.fn "ff" [e, f]) (↑j0 + 1) := by
    exact_mod_cast L.pow.int_defined (I.ext.fn "ff" [e, f]) (j0 + 1) hδ
  have k1 : P.pow (I.ext.fn "ff" [e, f]) (↑j0 + 1) =
      (I.ext.fn "ff" [e, f]) ^ j0 * I.ext.fn "ff" [e, f] := by
    rw [← Int.cast_one, ← Int.cast_add, L.pow.pow_int, zpow_add₀ hδ, zpow_one]
  have i2 := L.pow.int_defined _ j0 hy
  have k2 : P.pow (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) (↑j0) =
      (I.sin (e + f * x)) ^ j0 * ((I.ext.fn "ff" [e, f]) ^ j0)⁻¹ := by
    rw [L.pow.pow_int, mul_zpow, inv_zpow]
  simp only [hb0, hb1]
  and_intros <;> try assumption
  · ring
  · rw [k0, k1, k2]
    have hz := zpow_ne_zero j0 hδ
    field_simp
  · exact .inr (.inl (mul_ne_zero (mul_ne_zero hc hf) (inv_ne_zero hδ)))

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.conditions rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.body rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower] at hc' hF
  simp only [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.heads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.heads, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_instance_complex :
    let r := rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  norm_num [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, hs', Complex.slitPlane_ne_zero hs',
    Complex.one_mem_slitPlane]

private theorem cos_linear_excluded_points_are_isolated (E : HeadInterpretation ℝ)
    (cs : List Condition) (body : Expr) (hf : .ne (.var "f") (.int 0) ∈ cs) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" cs body
      [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have hf0 : env "f" ≠ 0 := by
    simpa [evalWithPowers] using (hc _ hf).2.2
  have h := (Real.hasDerivAt_cos (env "e" + env "f" * t)).comp t
    (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt
  have hn := eventually_ne_zero_of_hasDerivAt h (fun hz => mul_ne_zero
    (neg_ne_zero.2 (by
      intro hs
      change Real.cos (env "e" + env "f" * t) = 0 at hz
      have h := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
      rw [hs, hz] at h
      norm_num at h)) hf0)
  exact hn.mono fun v hv => ⟨by trivial, by simpa [evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hv⟩

/-- Use the positive square root of the squared cosine where the written chart exists. -/
def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal : CalculusRule := { rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.var "m"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal.heads := rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.heads

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal.heads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal.heads, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower.heads, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 2) rfl), ?_⟩
  exact rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower_holds_of_laws (InterpretationLaws.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hC : Real.cos (env "e" + env "f" * x) ≠ 0 := by
        have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
        simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h
      have h := sq_pos_of_ne_zero hC
      exact .inl (by simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h))

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal_instance_real :
    let r := rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 1 else if s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePowerReal, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithIntegerSinePower, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

end OSR.Rubi
