module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedNestedPower
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules001To048
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Rubi section 4.5.2.1: the power of a power of a secant or a cosecant

The factor `c^k (c u^p)^(n - k) / u^(p (n - k))` is locally constant.
-/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.conditions rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.var "p")), ((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
        (.fn "k" (.args [(.var "n")]))))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.conditions F' rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.result rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K at *
  obtain ⟨⟨_, j, rfl⟩, _⟩ := hc
  obtain ⟨⟨d1, h1⟩, ⟨-, h2⟩, h3⟩ := hF
  obtain ⟨-, hr⟩ := hz
  have D := FunctionHasDerivativeAt.sec L.fn d1 rfl
  have x0 := L.pow.ne_zero _ _ h2
  have y0 := L.pow.ne_zero _ _ h3
  obtain ⟨g1, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c * P.pow (d * I.fn .sec (e + f * x)) p) (p := n) (q := n) 1 0 (-j)
    (n + -1 * (j : 𝕜)) h3 h3 (by push_cast; ring)
  obtain ⟨g3, g4⟩ := L.alg.mul_int (d * I.fn .sec (e + f * x)) p j h2
  obtain ⟨g5, g6⟩ := L.alg.add (d * I.fn .sec (e + f * x)) (p * (n + -1 * (j : 𝕜))) (p * (j : 𝕜)) hr g3
  have eq : p * (n + -1 * (j : 𝕜)) + p * (j : 𝕜) = n * p := by ring
  rw [eq] at g5 g6
  have w0 := L.alg.ne_zero _ _ hr
  have c0 : c ≠ 0 := left_ne_zero_of_mul y0
  have p0 := L.alg.ne_zero _ _ h2
  have s0 : I.fn .sec (e + f * x) ≠ 0 := right_ne_zero_of_mul x0
  have r0 : d ≠ 0 := left_ne_zero_of_mul x0
  have cj : P.powDefined c (j : 𝕜) := L.pow.int_defined c j c0
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · field_simp
    ring
  · rw [g2, g6, g4, L.pow.pow_int, zpow_one, zpow_zero, mul_zpow]
    have c1 := zpow_ne_zero j c0
    have p1 := zpow_ne_zero j p0
    simp only [zpow_neg]
    generalize P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (j : 𝕜))) = X1 at *
    generalize P.pow (d * I.fn .sec (e + f * x)) p ^ j = X2 at *
    generalize c ^ j = X3 at *
    field_simp

theorem rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.conditions rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.body rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting] at hc'
  simp only [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by
    have h := hF.self_of_nhds
    slope_values [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting] at h
    exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h.2.1.2)
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting] at hv ⊢
      exact hv.1.1,
      ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := env "e") (b := env "f") hc'.2 (hF.mono fun v hv => by
        slope_values [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting] at hv
        exact hv.1.1)).const_mul (c := env "d") d0).congr fun v => by
      slope_values [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting]⟩

/-- Off the branch cut of the power, over ℂ. -/
theorem rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.heads rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting.heads]) rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting]))

theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.conditions rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.var "p")), ((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
        (.fn "k" (.args [(.var "n")]))))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.conditions F' rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.result rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K at *
  obtain ⟨⟨_, j, rfl⟩, _⟩ := hc
  obtain ⟨⟨d1, h1⟩, ⟨-, h2⟩, h3⟩ := hF
  obtain ⟨-, hr⟩ := hz
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have x0 := L.pow.ne_zero _ _ h2
  have y0 := L.pow.ne_zero _ _ h3
  obtain ⟨g1, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c * P.pow (d * I.fn .csc (e + f * x)) p) (p := n) (q := n) 1 0 (-j)
    (n + -1 * (j : 𝕜)) h3 h3 (by push_cast; ring)
  obtain ⟨g3, g4⟩ := L.alg.mul_int (d * I.fn .csc (e + f * x)) p j h2
  obtain ⟨g5, g6⟩ := L.alg.add (d * I.fn .csc (e + f * x)) (p * (n + -1 * (j : 𝕜))) (p * (j : 𝕜)) hr g3
  have eq : p * (n + -1 * (j : 𝕜)) + p * (j : 𝕜) = n * p := by ring
  rw [eq] at g5 g6
  have w0 := L.alg.ne_zero _ _ hr
  have c0 : c ≠ 0 := left_ne_zero_of_mul y0
  have p0 := L.alg.ne_zero _ _ h2
  have s0 : I.fn .csc (e + f * x) ≠ 0 := right_ne_zero_of_mul x0
  have r0 : d ≠ 0 := left_ne_zero_of_mul x0
  have cj : P.powDefined c (j : 𝕜) := L.pow.int_defined c j c0
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · field_simp
    ring
  · rw [g2, g6, g4, L.pow.pow_int, zpow_one, zpow_zero, mul_zpow]
    have c1 := zpow_ne_zero j c0
    have p1 := zpow_ne_zero j p0
    simp only [zpow_neg]
    generalize P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (j : 𝕜))) = X1 at *
    generalize P.pow (d * I.fn .csc (e + f * x)) p ^ j = X2 at *
    generalize c ^ j = X3 at *
    field_simp

theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.conditions rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.body rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected] at hc'
  simp only [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by
    have h := hF.self_of_nhds
    slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected] at h
    exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h.2.1.2)
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected] at hv ⊢
      exact hv.1.1,
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := env "e") (b := env "f") hc'.2 (hF.mono fun v hv => by
        slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected] at hv
        exact hv.1.1)).const_mul (c := env "d") d0).congr fun v => by
      slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected]⟩

/-- Off the branch cut of the power, over ℂ. -/
theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.heads rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected.heads]) rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingCorrected]))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected.conditions rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected.body
        rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected.result rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) p * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .csc (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .csc (e + f * x)) p = c * P.pow (d * I.fn .csc (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .csc (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .csc
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .csc (e + f * x) * h)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected.heads
    rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected.heads],
        fun E _ => rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
