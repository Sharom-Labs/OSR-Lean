module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.TrigonometricRadicands
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RotatedTransfer
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionInIntegralSums
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

section

set_option linter.unusedSimpArgs false

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.1.1.2 #38, where a - b sin(e + f x) is not 0 -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.pow (.var "f") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.pow (.app2 .add (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I3", (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 203904
  description := "RUBI 4.1.1.2 #38, where a - b sin(e + f x) is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#38"

/-- The heads `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.conditions rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] using hv⟩

/-- The written discriminant root must exist, but it need not be nonzero. -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot : CalculusRule := { rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate with
  id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38"
  conditions := [.ne (.var "g") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0),
    .eq (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))
      (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))] }

noncomputable def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.conditions rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot] using hv⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.conditions (undefinedAtZerosOf rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.excluded) rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.result rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.integrals rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.substs := by
  refine L.substitution_third (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate, undefinedAtZerosOf, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil] at hF hN ⊢
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨g0, f0, b0, rq, -⟩ := hc
  obtain ⟨⟨rG, B0⟩, C0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have RG := L.root_sq _ rG
  have G0 := L.root_ne_zero rG V0
  have Rq := L.root_sq _ rq
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hP : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination Rq - b ^ 2 * q
  have P0 : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) ≠ 0 := hP ▸ neg_ne_zero.2 (mul_ne_zero B0 C0)
  have X0 := left_ne_zero_of_mul P0
  have Y0 := right_ne_zero_of_mul P0
  have h3 : g ^ 2 * (a ^ 2 + -1 * b ^ 2) + b ^ 2 * (g * I.cos (e + f * x)) ^ 2 = g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination g ^ 2 * b ^ 2 * q
  have Z0 : g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) ≠ 0 := mul_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero B0 C0)
  have hi : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by rw [← mul_inv, hP, inv_neg]
  have hk : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = 2 * b * I.cos (e + f * x) * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by
    have : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = (((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))) * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) = X at *
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = Y at *
      field_simp
    rw [this, hi]
    ring
  rw [h3]
  refine ⟨a * g * (2 * b)⁻¹, -1 * a * g * (2 * b)⁻¹, b * g * f⁻¹,
    ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 X0⟩, V0⟩, ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 Y0⟩, V0⟩, ⟨⟨rG, Z0⟩, V0⟩, ?_, fun _ _ _ => ⟨⟨⟨mul_ne_zero h2 b0, mul_ne_zero h2 b0⟩, f0⟩, rfl⟩⟩
  have e1 : a * g * (2 * b)⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)))⁻¹) + -1 * a * g * (2 * b)⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)))⁻¹) =
      a * g * (2 * b)⁻¹ * (I.root (g * I.cos (e + f * x)) 2)⁻¹ * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
    rw [mul_inv (I.root (g * I.cos (e + f * x)) 2), mul_inv (I.root (g * I.cos (e + f * x)) 2)]
    ring
  rw [e1, hk]
  simp only [zero_mul, zero_div, add_zero]
  generalize (I.root (-1 * a ^ 2 + b ^ 2) 2) = r at *
  generalize (I.root (g * I.cos (e + f * x)) 2) = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have C1 : a - b * s ≠ 0 := fun h => C0 (by linear_combination h)
  rw [show a + -1 * b * s = a - b * s by ring]
  linear_combination (norm := (field_simp; ring)) a * (G * ((a + b * s) * (a - b * s)))⁻¹ * RG

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.conditions (undefinedAtZerosOf rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.excluded) rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.result rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.integrals rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.substs := by
  intro env hc
  refine rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_of_laws L T env (fun c hm => ?_)
  simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hc _ (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate])
  · exact hc _ (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate])
  · exact hc _ (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate])
  · have h := hc (.ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)) (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate])
    exact ⟨h.1, h.1, rfl⟩

/-- Instance over both fields: `a = g = f = 1`, `b = 2`, and `e = 0`, near `x = 0`. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

/-- Rotate the two coefficients together; their constant discriminant then approaches its principal value. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_complex :
    rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads .complex := by
  have old := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts
  obtain ⟨⟨nC, nF⟩, nes, nex⟩ := CalculusRule.hasNoConstantArguments_iff.1
    (show rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.hasNoConstantArguments = true by decide)
  have hr : rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.canUseRotatedParameters []
      [("a", [([], 1)]), ("b", [([], 1)])] = true := by decide
  unfold CalculusRule.canUseRotatedParameters at hr
  split at hr
  · refine ⟨old.1, fun E hE => ?_⟩
    obtain ⟨-, -, h⟩ := holdsOffBranchCutsWithPowers_iff.1 (old.2 E hE)
    refine ⟨fun hn => absurd rfl hn, fun env hc t _ e he => ?_,
      holdsOnDomain_of_complexRoots nC
        (hasNoConstantArguments_undefinedAtZerosOf (hasNoConstantArguments_undefinedOnBranchCutsOf nF nes) nex)
        (holdsOnDomain_of_rotated hr (holdsForIntegrandWithPowers_iff.2 h))⟩
    have hf : env "f" ≠ 0 := by
      simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.2
    have hb : env "b" ≠ 0 := by
      simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.2
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e")
      (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) hb) hf t).mono fun v hv => ?_
    exact ⟨by simp [HasValueOffCuts], by simpa [evalWithPowers, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] using hv⟩
  · cases hr

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

/-- Rotate the two coefficients together; their constant discriminant then approaches its principal value. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_complex :
    rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.heads .complex := by
  have old := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_holds_off_all_cuts
  obtain ⟨⟨nC, nF⟩, nes, nex⟩ := CalculusRule.hasNoConstantArguments_iff.1
    (show rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.hasNoConstantArguments = true by decide)
  have hr : rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot.canUseRotatedParameters []
      [("a", [([], 1)]), ("b", [([], 1)])] = true := by decide
  unfold CalculusRule.canUseRotatedParameters at hr
  split at hr
  · refine ⟨old.1, fun E hE => ?_⟩
    obtain ⟨-, -, h⟩ := holdsOffBranchCutsWithPowers_iff.1 (old.2 E hE)
    refine ⟨fun hn => absurd rfl hn, fun env hc t _ e he => ?_,
      holdsOnDomain_of_complexRoots nC
        (hasNoConstantArguments_undefinedAtZerosOf (hasNoConstantArguments_undefinedOnBranchCutsOf nF nes) nex)
        (holdsOnDomain_of_rotated hr (holdsForIntegrandWithPowers_iff.2 h))⟩
    have hf : env "f" ≠ 0 := by
      simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
    have hb : env "b" ≠ 0 := by
      simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.2
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e")
      (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) hb) hf t).mono fun v hv => ?_
    exact ⟨by simp [HasValueOffCuts], by simpa [evalWithPowers, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] using hv⟩
  · cases hr

/-- Equal affine coefficients give a zero discriminant, with nonzero denominators at zero. -/
def defined_discriminant_rule035_sample {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "e" then 0 else 1

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_instance_real :
    let r := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real defined_discriminant_rule035_sample c) ∧
      DefinedWithPowers .real PowerExtension.real (Function.update defined_discriminant_rule035_sample "x" 0)
        (undefinedAtZerosOf r.body r.excluded) := by
  norm_num [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate, defined_discriminant_rule035_sample, undefinedAtZerosOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, Toolkit.intValue_real_two]

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot_instance_complex :
    let r := rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex defined_discriminant_rule035_sample c) ∧
      DefinedWithPowers .complex PowerExtension.complex (Function.update defined_discriminant_rule035_sample "x" 0)
        (undefinedAtZerosOf r.body r.excluded) := by
  norm_num [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionWithDefinedDiscriminantRoot, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate, defined_discriminant_rule035_sample, undefinedAtZerosOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Toolkit.intValue_complex_two]

/-- RUBI 4.1.1.2 #39, where a - b sin(e + f x) is not 0 -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.pow (.var "f") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I3", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.app2 .add (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  substs := [("I3", (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 203905
  description := "RUBI 4.1.1.2 #39, where a - b sin(e + f x) is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:39" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#39"

/-- The heads `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.conditions rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] using hv⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.conditions (undefinedAtZerosOf rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.excluded) rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.result rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.integrals rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.substs := by
  refine L.substitution_third (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate, undefinedAtZerosOf, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil] at hF hN ⊢
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, b0, rq, q0⟩ := hc
  obtain ⟨⟨rG, hB⟩, C0⟩ := hF
  have B0 := right_ne_zero_of_mul hB
  have q := L.fn.sq (e + f * x)
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have RG := L.root_sq _ rG
  have G0 := L.root_ne_zero rG V0
  have Rq := L.root_sq _ rq
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hP : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination Rq - b ^ 2 * q
  have P0 : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) ≠ 0 := hP ▸ neg_ne_zero.2 (mul_ne_zero B0 C0)
  have X0 := left_ne_zero_of_mul P0
  have Y0 := right_ne_zero_of_mul P0
  have h3 : g ^ 2 * (a ^ 2 + -1 * b ^ 2) + b ^ 2 * (g * I.cos (e + f * x)) ^ 2 = g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination g ^ 2 * b ^ 2 * q
  have Z0 : g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) ≠ 0 := mul_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero B0 C0)
  have hi : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by rw [← mul_inv, hP, inv_neg]
  have hk : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -(2 * (I.root (-1 * a ^ 2 + b ^ 2) 2)) * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by
    have : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))) * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) = X at *
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = Y at *
      field_simp
      ring
    rw [this, hi]
    ring
  rw [h3]
  refine ⟨-1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹, -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹, b * g * f⁻¹,
    ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 X0⟩, V0⟩, ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 Y0⟩, V0⟩, ⟨⟨rG, mul_ne_zero G0 Z0⟩, V0⟩, ?_, fun _ _ _ => ⟨⟨⟨⟨rq, mul_ne_zero h2 q0⟩, rq, mul_ne_zero h2 q0⟩, f0⟩, rfl⟩⟩
  have e1 : -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)))⁻¹) + -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)))⁻¹) =
      -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (I.root (g * I.cos (e + f * x)) 2)⁻¹ * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
    rw [mul_inv (I.root (g * I.cos (e + f * x)) 2), mul_inv (I.root (g * I.cos (e + f * x)) 2)]
    ring
  rw [e1, hk]
  simp only [zero_mul, zero_div, add_zero]
  generalize (I.root (-1 * a ^ 2 + b ^ 2) 2) = r at *
  generalize (I.root (g * I.cos (e + f * x)) 2) = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have C1 : a - b * s ≠ 0 := fun h => C0 (by linear_combination h)
  rw [show a + -1 * b * s = a - b * s by ring]
  field_simp
  ring

/-- Instance over both fields: `a = g = f = 1`, `b = 2`, and `e = 0`, near `x = 0`. -/
theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

/-- Rotate the two coefficients together; their constant discriminant then approaches its principal value. -/
theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_complex :
    rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads .complex := by
  have old := rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts
  obtain ⟨⟨nC, nF⟩, nes, nex⟩ := CalculusRule.hasNoConstantArguments_iff.1
    (show rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.hasNoConstantArguments = true by decide)
  have hr : rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.canUseRotatedParameters []
      [("a", [([], 1)]), ("b", [([], 1)])] = true := by decide
  unfold CalculusRule.canUseRotatedParameters at hr
  split at hr
  · refine ⟨old.1, fun E hE => ?_⟩
    obtain ⟨-, -, h⟩ := holdsOffBranchCutsWithPowers_iff.1 (old.2 E hE)
    refine ⟨fun hn => absurd rfl hn, fun env hc t _ e he => ?_,
      holdsOnDomain_of_complexRoots nC
        (hasNoConstantArguments_undefinedAtZerosOf (hasNoConstantArguments_undefinedOnBranchCutsOf nF nes) nex)
        (holdsOnDomain_of_rotated hr (holdsForIntegrandWithPowers_iff.2 h))⟩
    have hf : env "f" ≠ 0 := by
      simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.2
    have hb : env "b" ≠ 0 := by
      simpa [evalWithPowers] using (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.2
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e")
      (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) hb) hf t).mono fun v hv => ?_
    exact ⟨by simp [HasValueOffCuts], by simpa [evalWithPowers, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] using hv⟩
  · cases hr

end OSR.Rubi

end
