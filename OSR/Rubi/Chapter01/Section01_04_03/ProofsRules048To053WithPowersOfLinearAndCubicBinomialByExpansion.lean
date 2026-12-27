module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicRootOverLinearExpansions -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_04_03.ProofsNestedSquareRootSubstitution -- shake: keep (proof discovery)
import OSR.Toolkit.MiscellaneousAlgebraic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3))))) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I3", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11912
  description := "RUBI 1.3.3 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:36" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#36"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" _ _ _ _
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have h3 : intValue? (3 : ℝ) = some 3 := by simpa using intValue?_intCast (α := ℝ) 3
  have hm : intValue? (-1 : ℝ) = some (-1) := by simpa using intValue?_intCast (α := ℝ) (-1)
  have hh := hc
  simp [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, h3] at hh
  obtain ⟨hn, hd⟩ := hh
  simp [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hm, h2, h3] at hF
  have hpos := Toolkit.cubic_radicand_pos (c := env "c") (d := env "d") (by simpa [sub_eq_add_neg] using hn)
    hF.1
  have hposN : ∀ᶠ w in 𝓝 t, 0 < env "a" + env "b" * w^3 :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_id.pow 3)))).mem_nhds hpos
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> filter_upwards [hF.2, hposN] with w hw hp <;>
      simp [Defined, eval, FieldInterpretation.real, hm, h2, h3, hw, hp.le, Real.sqrt_ne_zero'.mpr hp]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, h3, hm, hd]
  · simp only [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2', h3'⟩ := hΦ
    simp [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, h2, h3, hm] at h1 h2' h3' ⊢
    apply (((h1.const_mul _).add (h2'.const_mul _)).add (h3'.const_mul _)).congr_deriv
    have hL := hF.2.self_of_nhds
    have hS := Real.sq_sqrt hpos.le
    field_simp [hd, hL, Real.sqrt_ne_zero'.mpr hpos]
    linear_combination (norm := ring1) -(env "d"^3) * hS

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_real_integer_exponents : rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion, rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate]) (by simp)
    rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.conditions rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.body rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.result rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : -d ^ 3 ≠ 0 := by
    rw [show -d ^ 3 = (-1) * d ^ 3 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  obtain rfl : a = (-1) * 2 * b * c ^ 3 / -d ^ 3 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  refine ⟨⟨⟨Or.inr H5, (L.pow_ne H5)⟩, Or.inr H5, H6⟩, ⟨mul_ne_zero (by norm_num) (H1),
      mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hx1 : P.pow ((-1) * 2 * b * c ^ 3 / -d ^ 3 + b * x ^ 3) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H5)
  have hn2 : c + d * x ≠ 0 := fun h => H6 (by linear_combination P.pow ((-1) * 2 * b * c ^ 3 / -d ^ 3 + b * x ^ 3) (1 * 3⁻¹) * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow ((-1) * 2 * b * c ^ 3 / -d ^ 3 + b * x ^ 3) (1 * 3⁻¹) = X1 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_real : rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.HoldsForAllExponents .real := rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_complex : rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule051OneOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.conditions rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.body rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.result rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  refine ⟨⟨⟨Or.inr H5, (L.pow_ne H5)⟩, Or.inr H5, H6⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : P.pow (a + b * x ^ 3) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H5)
  have hn1 : c + d * x ≠ 0 := fun h => H6 (by linear_combination P.pow (a + b * x ^ 3) (1 * 3⁻¹)
      * h)
  have hn2 : c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 3) (1 * 3⁻¹) = X1 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_real : rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.HoldsForAllExponents .real := rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_complex : rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule053LinearOverProductOfLinearAndCubeRootOfCubicBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion.conditions rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion.body rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion.result rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : c ^ 3 ≠ 0 := by
    rw [show c ^ 3 = c ^ 3 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : b = a * d ^ 3 / c ^ 3 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6⟩ := hF
  have hr1 : a + a * d ^ 3 / c ^ 3 * x ^ 3 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := a
      * d ^ 3 / c ^ 3) 2 (f := fun y => a + a * d ^ 3 / c ^ 3 * y ^ 3)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  refine ⟨⟨⟨H5, (L.root_ne_zero H5 hr1)⟩, H5, (L.root_ne_zero H5 hr1)⟩, ⟨H4, pow_ne_zero _ (H4)⟩, ?_⟩
  have hx1 : I.root (a + a * d ^ 3 / c ^ 3 * x ^ 3) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 : c ^ 3 * I.root (a + a * d ^ 3 / c ^ 3 * x ^ 3) 2 ^ 2 = a * (c + d * x) * (c ^ 2 - c
      * d * x + d ^ 2 * x ^ 2) := by
    rw [L.root_sq _ H5]; field_simp; ring
  have hn4 : c ^ 2 - c * d * x + d ^ 2 * x ^ 2 ≠ 0 := fun h => hr1 (by
    rw [show a + a * d ^ 3 / c ^ 3 * x ^ 3 = (c ^ 2 - c * d * x + d ^ 2 * x ^ 2) * (a * (c + d
        * x) / c ^ 3) by (field_simp; ring), h, zero_mul])
  have hn5 : (c ^ 3 + d ^ 3 * x ^ 3) ≠ 0 := by
    rw [show (c ^ 3 + d ^ 3 * x ^ 3) = (c + d * x) * (c ^ 2 - c * d * x + d ^ 2 * x ^ 2) by ring]
    exact mul_ne_zero (H6) (hn4)
  have hd1 : (c ^ 3 + d ^ 3 * x ^ 3) ≠ 0 := hn5
  generalize I.root (a + a * d ^ 3 / c ^ 3 * x ^ 3) 2 = X1 at *
  obtain rfl : a = c ^ 3 * X1 ^ 2 / (c ^ 3 + d ^ 3
      * x ^ 3) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_real : rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion.HoldsForAllExponents .real := rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_complex : rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
