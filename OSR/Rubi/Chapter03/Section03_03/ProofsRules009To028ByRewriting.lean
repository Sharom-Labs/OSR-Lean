module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules004To053
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.OppositeRoots
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmLinear
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: factors in another order, locally constant factors, and roots of a product -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.3 #18: the same function, with its factors in another order. -/
theorem rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.conditions rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.body rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals := by
  intro env _ t hF
  simp only [rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_real : rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsForAllExponents .real := rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws _ _

theorem rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_complex : rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws _ _

/-- RUBI 3.3 #19: the same function, with its factors in another order. -/
theorem rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting.conditions rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting.body rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting.result rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting.integrals := by
  intro env _ t hF
  simp only [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.1.2, h.1.1, h.2⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting_holds_real : rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting.HoldsForAllExponents .real := rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting_holds_of_laws _ _

theorem rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting_holds_complex : rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting_holds_of_laws _ _

/-- RUBI 3.3 #23: the same function, with its factors in another order. -/
theorem rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.conditions rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.body rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals := by
  intro env _ t hF
  simp only [rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_real : rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsForAllExponents .real := rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws _ _

theorem rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_complex : rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws _ _

/-- RUBI 3.3 #9: integration by parts with `(d + e x)/(f + g x)`. -/
theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.conditions rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.body rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.result rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "n" = n, env "p" = p at *
  have h := hF.self_of_nhds
  have or2 : ∀ v, (¬f + g * v = 0 ∨ P.powDefined ((f + g * v) ^ 2) (-1)) → f + g * v ≠ 0 := fun v h =>
    h.elim id fun h h0 => K.ne_zero _ _ h (by rw [h0]; ring)
  have shift : ∀ v, P.powDefined v p → P.powDefined v (p + -1) := fun v hv => by
    simpa using K.shift_defined _ _ (-1) hv
  refine ⟨hF.mono fun v w => ⟨⟨w.1.1, shift _ w.1.2⟩, .inl (or2 v w.2)⟩, fun Φ hΦ =>
    ⟨hF.mono fun v w => ⟨⟨w.1, .inl ⟨hcs.1, or2 v w.2⟩⟩, .inl hcs.1⟩, ?_⟩⟩
  have hu := K.ne_zero _ _ h.1.1.1
  have hv := or2 t h.2
  have hS := hasDerivAt_pow_of_hasDerivAt K (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2) h.1.2
  have hU := K.ne_zero _ _ h.1.2
  have hk : e * f + -(d * g) ≠ 0 := hcs.1
  refine ((((((hasDerivAt_id' t).const_mul e).const_add d).fun_mul hS).fun_mul
    ((((hasDerivAt_id' t).const_mul g).const_add f).const_mul (e * f + -(d * g)) |>.fun_inv
      (mul_ne_zero hk hv))).fun_add (hΦ.const_mul (b * e * n * p * (e * f + -(d * g))⁻¹)).fun_neg).congr_deriv ?_
  have hp : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + -1) =
      P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n))⁻¹ := by
    rw [← sub_eq_add_neg]
    exact (K.pow_sub_one _ hU).trans (div_eq_mul_inv _ _)
  rw [hp]
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = S at *
  generalize a + b * I.ln (c * P.pow (d + e * t) n) = V at *
  field_simp
  ring

theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction_holds_real : rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.HoldsForAllExponentsWithHeads rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.heads], fun E _ => rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction_holds_complex : rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.HoldsForAllExponentsWithHeads rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 3.3 #53: integration by parts with the integral of `1/√(f1 f2 + g1 g2 x²)`. -/
theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (A : InterpretationLaws I P) (L : LogDerivativeLaws I)
    (R : OppositeRoots I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.conditions rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.body rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.result rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.integrals := by
  have K := A.pow
  intro env hcs t hF Φ hΦ
  simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF hΦ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f1" = f1, env "g1" = g1,
    env "f2" = f2, env "g2" = g2, env "n" = n at *
  have h := hF.self_of_nhds
  have key : ∀ v, (I.rootDefined (f1 + g1 * v) 2 ∧ I.rootDefined (f2 + g2 * v) 2) ∧
      (¬I.root (f1 + g1 * v) 2 = 0 ∧ ¬I.root (f2 + g2 * v) 2 = 0 ∨
        P.powDefined (I.root (f1 + g1 * v) 2 * I.root (f2 + g2 * v) 2) (-1)) →
      (I.rootDefined (f1 * f2 + g1 * g2 * v ^ 2) 2 ∧ I.root (f1 * f2 + g1 * g2 * v ^ 2) 2 =
        I.root (f1 + g1 * v) 2 * I.root (f2 + g2 * v) 2) ∧ I.root (f1 * f2 + g1 * g2 * v ^ 2) 2 ≠ 0 := fun v w => by
    have hr : I.root (f1 + g1 * v) 2 ≠ 0 ∧ I.root (f2 + g2 * v) 2 ≠ 0 :=
      w.2.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
    have h1 := R.mul f1 g1 f2 g2 v hcs.1 hcs.2.1 hcs.2.2.1 w.1.1 w.1.2 (A.ne_zero_of_root_ne_zero w.1.1 hr.1)
      (A.ne_zero_of_root_ne_zero w.1.2 hr.2)
    exact ⟨h1, h1.2 ▸ mul_ne_zero hr.1 hr.2⟩
  refine ⟨⟨hF.mono fun v w => ⟨(key v w.2).1.1, .inl (key v w.2).2⟩, hF.mono fun v w => .inl (K.ne_zero _ _ w.1.1)⟩,
    hF.mono fun v w => w.1, ?_⟩
  refine ((hΦ.1.fun_mul (deriv_add_ln_linear K L a b h.1.1 h.1.2)).fun_add
    (hΦ.2.const_mul (b * e * n)).fun_neg).congr_deriv ?_
  rw [(key t h.2).1.2]
  ring

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts_holds_real : rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.HoldsForAllExponentsWithHeads rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.heads],
    fun E _ => rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (OppositeRoots.realWithHeads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts_holds_complex : rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.HoldsForAllExponentsWithHeads rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (OppositeRoots.complex_away_from_log_cut E)

/-- The balance and the two factors of the written constant divisor. -/
def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingBalanceConditions : List Condition :=
  [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0), .ne (.var "f1") (.int 0), .ne (.var "f2") (.int 0)]

/-- RUBI 3.3 #17: the factor `√w/(√u √v)` with `u v = f1 f2 w` is locally constant. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_of_balance {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    {cs : List Condition} (hs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingBalanceConditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2"))
        (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.result rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hs _ hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingBalanceConditions] at hc
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f1" = f1, env "g1" = g1, env "f2" = f2,
    env "g2" = g2, env "n" = n at *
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
  · generalize I.root (1 + g1 * g2 * (f1 * f2)⁻¹ * x ^ 2) 2 = r at rw0 ⊢
    field_simp

/-- The original proof interface also permits the written nonzero-slope selector. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    {cs : List Condition} (hs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2"))
        (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.result rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.integrals := by
  apply rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_of_balance L ?_ hB
  intro env h
  have h := hs env h
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at h
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingBalanceConditions] at ⊢
  tauto

theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.conditions rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.body rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at hc
  simp only [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  obtain ⟨h1, h2, h4, h3⟩ := hc
  refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_conjugate_linear_product t h1 h2 h3 h4).congr fun v => ?_⟩ <;>
    slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting]
  exact mul_ne_zero h2 h3

/-- Off the branch cut of the new root, over ℂ. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_complex : rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.HoldsForAllExponentsWithHeads rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting.heads]) rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ h => h) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting]))

/-- RUBI 3.3 #17 for `f1 f2 > 0`, over ℝ. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate_holds_real :
    rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate.HoldsForAllExponentsWithHeads rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate.heads], fun E _ => rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (cs := rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate.conditions) (fun env h => by
      slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate] at h
      slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at ⊢
      tauto)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => by
      have L := InterpretationLaws.realWithHeads E
      have hx := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingNondegenerate] at hc
      slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at hx ⊢
      obtain ⟨q0, q1, q3, q2, q4⟩ := hc
      obtain ⟨-, ⟨r1, r2⟩, hr⟩ := hx
      have u0 := L.ne_zero_of_root_ne_zero r1 (left_ne_zero_of_mul hr)
      have v0 := L.ne_zero_of_root_ne_zero r2 (right_ne_zero_of_mul hr)
      have hu : 0 < env "f1" + env "g1" * x := lt_of_le_of_ne (by simpa using r1.2) (Ne.symm u0)
      have hv : 0 < env "f2" + env "g2" * x := lt_of_le_of_ne (by simpa using r2.2) (Ne.symm v0)
      rw [one_add_mul_sq_eq_opposite_linear_factors q0 q1 q2]
      exact .inl (mul_pos (inv_pos.2 q4) (mul_pos hu hv)))⟩

/-- The positive constant scale is the only new test for this real radical normalization. -/
def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale : CalculusRule := { rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting with
  id := "integration.rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0), .gt (.app2 .mul (.var "f1") (.var "f2")) (.int 0)] }

def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.heads : List HeadSemantics := []

/-- The literal real rewrite also covers constant affine radicands. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale_holds_real : rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.HoldsForAllExponentsWithHeads rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.heads], fun E _ => ?_⟩
  apply rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting_holds_of_balance (InterpretationLaws.realWithHeads E) (cs := rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale.conditions)
  · intro env h
    slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale] at h
    slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingBalanceConditions] at ⊢
    have hp : 0 < env "f1" * env "f2" := h.2
    exact ⟨h.1, left_ne_zero_of_mul hp.ne', right_ne_zero_of_mul hp.ne'⟩
  · apply restrictedIntegrandHasValueAndPowers_real E _ _ [] _
    intro env hc x hF _
    have L := InterpretationLaws.realWithHeads E
    have hx := hF.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithPositiveWrittenScale] at hc
    slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at hx ⊢
    obtain ⟨hb, hp⟩ := hc
    obtain ⟨-, ⟨r1, r2⟩, hr⟩ := hx
    have u0 := L.ne_zero_of_root_ne_zero r1 (left_ne_zero_of_mul hr)
    have v0 := L.ne_zero_of_root_ne_zero r2 (right_ne_zero_of_mul hr)
    have hu : 0 < env "f1" + env "g1" * x := lt_of_le_of_ne (by simpa using r1.2) (Ne.symm u0)
    have hv : 0 < env "f2" + env "g2" * x := lt_of_le_of_ne (by simpa using r2.2) (Ne.symm v0)
    rw [one_add_mul_sq_eq_opposite_linear_factors hb (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne')]
    exact .inl (mul_pos (inv_pos.2 hp) (mul_pos hu hv))

end OSR.Rubi
