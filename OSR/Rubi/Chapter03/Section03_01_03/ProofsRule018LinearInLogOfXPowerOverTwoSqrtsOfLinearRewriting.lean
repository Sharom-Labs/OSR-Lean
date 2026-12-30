module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules006To018
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: integration by parts with a logarithm -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The balance and the two factors of the written constant divisor. -/
def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingBalanceConditions : List Condition :=
  [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0), .ne (.var "d1") (.int 0), .ne (.var "d2") (.int 0)]

/-- RUBI 3.1.3 #14: the factor `√w/(√u √v)` with `u v = d1 d2 w` is locally constant. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_of_balance {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    {cs : List Condition} (hs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingBalanceConditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2"))
        (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.result rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hs _ hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingBalanceConditions] at hc
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "n" = n at *
  obtain ⟨q0, q1, q2⟩ := hc
  obtain ⟨hl, ⟨r1, r2⟩, hr⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero r1 (left_ne_zero_of_mul hr)
  have v0 := L.ne_zero_of_root_ne_zero r2 (right_ne_zero_of_mul hr)
  have w0 := L.pow.ne_zero _ _ hz
  have rw' := L.root_of_half _ _ 1 hz (by norm_num)
  have rw0 := L.root_ne_zero rw' w0
  have hd := mul_ne_zero q1 q2
  refine ⟨⟨hl, ⟨hd, rw'⟩, rw0⟩, ⟨⟨⟨hd, w0⟩, rw'⟩, ⟨u0, r1⟩, v0, r2⟩, ?_, ?_⟩
  · have := logDeriv_one_add_mul_sq_eq_sum_linear q0 q1 q2 u0 v0
    linear_combination 2⁻¹ * this
  · generalize I.root (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2) 2 = r at rw0 ⊢
    field_simp

/-- The original proof interface also permits the written nonzero-slope selector. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    {cs : List Condition} (hs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2"))
        (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.result rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.integrals := by
  apply rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_of_balance L ?_ hB
  intro env h
  have h := hs env h
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at h
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingBalanceConditions] at ⊢
  tauto

theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.conditions rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.body rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at hc
  simp only [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_conjugate_linear_product t h1 h2 h3 h4).congr fun v => ?_⟩ <;>
    slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting]
  exact mul_ne_zero h2 h3

/-- Off the branch cut of the new root, over ℂ. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_complex : rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.HoldsForAllExponentsWithHeads rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting.heads]) rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ h => h) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting]))

/-- RUBI 3.1.3 #14 for `d1 d2 > 0`, over ℝ. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate_holds_real :
    rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate.HoldsForAllExponentsWithHeads rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate.heads], fun E _ => rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (cs := rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate.conditions) (fun env h => by
      slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate] at h
      slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at ⊢
      tauto)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => by
      have L := InterpretationLaws.realWithHeads E
      have hx := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingNondegenerate] at hc
      slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at hx ⊢
      obtain ⟨q0, q1, q2, q3, q4⟩ := hc
      obtain ⟨-, ⟨r1, r2⟩, hr⟩ := hx
      have u0 := L.ne_zero_of_root_ne_zero r1 (left_ne_zero_of_mul hr)
      have v0 := L.ne_zero_of_root_ne_zero r2 (right_ne_zero_of_mul hr)
      have hu : 0 < env "d1" + env "e1" * x := lt_of_le_of_ne (by simpa using r1.2) (Ne.symm u0)
      have hv : 0 < env "d2" + env "e2" * x := lt_of_le_of_ne (by simpa using r2.2) (Ne.symm v0)
      rw [one_add_mul_sq_eq_opposite_linear_factors q0 q1 q2]
      exact .inl (mul_pos (inv_pos.2 q4) (mul_pos hu hv)))⟩

/-- The positive constant scale is the only new test for this real radical normalization. -/
def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale : CalculusRule := { rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting with
  id := "integration.rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0), .gt (.app2 .mul (.var "d1") (.var "d2")) (.int 0)] }

def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.heads : List HeadSemantics := []

/-- The literal real rewrite also covers constant affine radicands. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale_holds_real : rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.HoldsForAllExponentsWithHeads rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.heads], fun E _ => ?_⟩
  apply rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting_holds_of_balance (InterpretationLaws.realWithHeads E) (cs := rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.conditions)
  · intro env h
    slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale] at h
    slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingBalanceConditions] at ⊢
    have hp : 0 < env "d1" * env "d2" := h.2
    exact ⟨h.1, left_ne_zero_of_mul hp.ne', right_ne_zero_of_mul hp.ne'⟩
  · apply restrictedIntegrandHasValueAndPowers_real E _ _ [] _
    intro env hc x hF _
    have L := InterpretationLaws.realWithHeads E
    have hx := hF.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale] at hc
    slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at hx ⊢
    obtain ⟨hb, hp⟩ := hc
    obtain ⟨-, ⟨r1, r2⟩, hr⟩ := hx
    have u0 := L.ne_zero_of_root_ne_zero r1 (left_ne_zero_of_mul hr)
    have v0 := L.ne_zero_of_root_ne_zero r2 (right_ne_zero_of_mul hr)
    have hu : 0 < env "d1" + env "e1" * x := lt_of_le_of_ne (by simpa using r1.2) (Ne.symm u0)
    have hv : 0 < env "d2" + env "e2" * x := lt_of_le_of_ne (by simpa using r2.2) (Ne.symm v0)
    rw [one_add_mul_sq_eq_opposite_linear_factors hb (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne')]
    exact .inl (mul_pos (inv_pos.2 hp) (mul_pos hu hv))

end OSR.Rubi
