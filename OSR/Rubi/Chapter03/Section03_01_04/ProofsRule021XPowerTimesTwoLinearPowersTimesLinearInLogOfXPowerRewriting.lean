module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules006To021
public import OSR.Rubi.Chapter03.Section03_01_04.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: integration by parts with a logarithm, and a locally constant factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.1.4 #15: the factor `u ^ q v ^ q/w ^ q` with `u v = d1 d2 w` is locally constant. -/
theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    {cs : List Condition} (hs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2"))
        (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.result rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hs _ hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "n" = n, env "m" = m, env "q" = q at *
  obtain ⟨q0, q1, q2, q3⟩ := hc
  obtain ⟨⟨⟨hm, r1⟩, r2⟩, hl⟩ := hF
  have K := L.pow
  have u0 := K.ne_zero _ _ r1
  have v0 := K.ne_zero _ _ r2
  have w0 := K.ne_zero _ _ hz
  have hd := mul_ne_zero q1 q2
  have p0 := L.alg.ne_zero _ _ hz
  refine ⟨⟨⟨hm, hd, hz⟩, hl⟩, ⟨⟨⟨u0, r1⟩, v0, r2⟩, ⟨hd, w0⟩, hz⟩, ?_, ?_⟩
  · linear_combination -q * logDeriv_one_add_mul_sq_eq_sum_linear q0 q1 q2 u0 v0
  · generalize P.pow (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2) q = r at p0 ⊢
    field_simp

theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.conditions rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.body rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at hc
  simp only [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_conjugate_linear_product t h1 h2 h3 h4).congr fun v => ?_⟩ <;>
    slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting]
  exact mul_ne_zero h2 h3

/-- Off the branch cut of the new power, over ℂ. -/
theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting_holds_complex : rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.HoldsForAllExponentsWithHeads rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.heads]) rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ h => h) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting]))

/-- RUBI 3.1.4 #15 for `q ∈ ℤ` or `d1 d2 > 0`, over ℝ. -/
theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate_holds_real :
    rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate.HoldsForAllExponentsWithHeads rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate.heads], fun E _ => rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (cs := rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate.conditions) (fun env h => by
      slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate] at h
      slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at ⊢
      tauto)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => by
      have L := InterpretationLaws.realWithHeads E
      have hx := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate] at hc
      slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at hx ⊢
      obtain ⟨q0, q1, q2, q3, q4⟩ := hc
      have hu := L.pow.ne_zero _ _ hx.1.1.2
      have hv := L.pow.ne_zero _ _ hx.1.2
      rw [one_add_mul_sq_eq_opposite_linear_factors q0 q1 q2]
      have h0 := mul_ne_zero (inv_ne_zero (mul_ne_zero q1 q2)) (mul_ne_zero hu hv)
      by_cases hq : ∃ k : ℤ, env "q" = k
      · exact .inr ⟨h0, hq⟩
      · have h1 : 0 < env "d1" + env "e1" * x := hx.1.1.2.resolve_right fun h => hq h.2
        have h2 : 0 < env "d2" + env "e2" * x := hx.1.2.resolve_right fun h => hq h.2
        exact .inl (mul_pos (inv_pos.2 (q4.resolve_left hq)) (mul_pos h1 h2)))⟩

end OSR.Rubi
