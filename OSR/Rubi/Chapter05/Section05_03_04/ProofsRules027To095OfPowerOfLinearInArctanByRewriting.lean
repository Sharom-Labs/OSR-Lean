module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules013To033WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules093To104WithPowersOfLinearInArccotOrArctan
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: a locally constant factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factor `√(1 + c² x²)/√(d + e x²)` with `e = c² d` is locally constant. -/
theorem rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.conditions rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.conditions F' rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.result rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  subst hc
  obtain ⟨hl, hr, r0⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero hr r0
  have w0 := L.pow.ne_zero _ _ hz
  have hw := L.root_of_half _ _ 1 hz (by norm_num)
  have hw0 := L.root_ne_zero hw w0
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) := by ring
    have d0 : d ≠ 0 := fun h => u0 (by rw [h]; ring)
    rw [e1]
    field_simp
    ring
  · generalize I.root (1 + c ^ 2 * x ^ 2) 2 = r at *
    field_simp

theorem rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_real : rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting]
      exact .inl (by positivity))⟩

/-- Off the branch cut of `√(1 + c² x²)`, over ℂ. -/
theorem rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_complex : rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting.heads])
    (fun E => branchCutsAreThin_of_condition (.ne (.var "c") (.int 0))
      (branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => by
        slope_values [rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting] at hc
        obtain rfl := List.mem_singleton.1 he
        refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_one_add_mul_sq (t := t) hc.1).congr fun v => ?_⟩ <;>
          slope_values [AllConditionsHold]
        ring)
      fun env _ h t _ v e he => by
        obtain rfl := List.mem_singleton.1 he
        slope_values [AllConditionsHold] at h ⊢
        simp [not_not.1 h]) (.inl rfl)
    fun E => rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp))

/-- The factor `√(1 + c² x²)/√(d + e x²)` with `e = c² d` is locally constant. -/
theorem rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.conditions rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.conditions F' rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.result rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  subst hc
  obtain ⟨hl, hr, w0⟩ := hF
  have t0 : x ≠ 0 := left_ne_zero_of_mul w0
  have r0 := right_ne_zero_of_mul w0
  have u0 := L.ne_zero_of_root_ne_zero hr r0
  have w0 := L.pow.ne_zero _ _ hz
  have hw := L.root_of_half _ _ 1 hz (by norm_num)
  have hw0 := L.root_ne_zero hw w0
  have wx : ¬x * I.root (1 + c ^ 2 * x ^ 2) 2 = 0 := mul_ne_zero t0 hw0
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) := by ring
    have d0 : d ≠ 0 := fun h => u0 (by rw [h]; ring)
    rw [e1]
    field_simp
    ring
  · generalize I.root (1 + c ^ 2 * x ^ 2) 2 = r at *
    field_simp

theorem rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real : rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting]
      exact .inl (by positivity))⟩

/-- Off the branch cut of `√(1 + c² x²)`, over ℂ. -/
theorem rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex : rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting.heads])
    (fun E => branchCutsAreThin_of_condition (.ne (.var "c") (.int 0))
      (branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => by
        slope_values [rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting] at hc
        obtain rfl := List.mem_singleton.1 he
        refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_one_add_mul_sq (t := t) hc.1).congr fun v => ?_⟩ <;>
          slope_values [AllConditionsHold]
        ring)
      fun env _ h t _ v e he => by
        obtain rfl := List.mem_singleton.1 he
        slope_values [AllConditionsHold] at h ⊢
        simp [not_not.1 h]) (.inl rfl)
    fun E => rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp))

end OSR.Rubi
