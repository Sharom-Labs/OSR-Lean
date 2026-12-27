module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Toolkit.NoInstance
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.3.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction` with a change: the conditions f ≠ 0 and m ≠ 0; the tests that 2 m is an integer and m <
0 are not needed. Without it: the result divides by 2 a f m, so it has no value where that is 0,
although the integrand has one. -/
def rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction with
  id := rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0), .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)]}

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate_holds_of_laws_reduction [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.body)
      rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H1, hq1, H2, H3, H4⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨H9, hp2.1⟩, H9⟩, ⟨H9, H10⟩, (L.root_ne_zero H10 H6)⟩, ⟨⟨⟨⟨⟨H9, H8⟩, H9, H10⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))) (H4)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl, fun _ => H6⟩, ?_⟩
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * (4 * a ^ 2 * c * m + 4 * a ^ 2 * d * m * I.tan (e + f * x) + 4 * a * b * c * m * I.tan (e + f * x) + 4 * a * b * d * m * I.tan (e + f * x) ^ 2 + a * b * d * I.tan (e + f * x) ^ 2 + a * b * d + 2 * b ^ 2 * c * m * I.tan (e + f * x) ^ 2 + 2 * b ^ 2 * c * m + 2 * b ^ 2 * d * m * I.tan (e + f * x) ^ 3 + 2 * b ^ 2 * d * m * I.tan (e + f * x) + b ^ 2 * d * I.tan (e + f * x) ^ 3 + b ^ 2 * d * I.tan (e + f * x)))) / (4 * a * m * I.root (c + d * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * (2 * a * c * m + 2 * a * d * m * I.tan (e + f * x) - a * d * I.tan (e + f * x) - b * d * I.tan (e + f * x) ^ 2))) / (4 * m * I.root (c + d * I.tan (e + f * x)) 2 * a ^ 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.root (c + d * I.tan (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H6)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P)
    (E : QuadraticRadicandNonzeroLaw I) (S : ∀ u, HasStrictDerivAt I.sin (I.cos u) u)
    (C : ∀ u, HasStrictDerivAt I.cos (-I.sin u) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.integrals := by
  refine ReductionHoldsForAllExponents.of_added_zero_term (rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate_holds_of_laws_reduction L) fun env hcs t hF => ?_
  have hc : env "c" ^ 2 + env "d" ^ 2 ≠ 0 := by
    have := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs (.ne (.app2 .add (.pow (.var "c") (.int 2))
      (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate]))
    simpa [ConditionHolds, exprValue, TermIsDefined] using this
  have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate])
  have hF' := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, TermIsDefined, exprValue] at hF'
  have hT : ∀ᶠ v in 𝓝 t, I.tanDefined (env "e" + env "f" * v) ∧
      I.rootDefined (env "c" + env "d" * I.tan (env "e" + env "f" * v)) 2 :=
    hF'.1.1.and hF'.2.2
  have hv := add_mul_tan_ne_zero_of_sqrt_defined E L.fn S C hf hc (L.fn.tan_ne _ hT.self_of_nhds.1)
    (hT.mono fun v hv => hv.2)
  refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
  simp [TermIsDefined, exprValue]
  exact ⟨hT.self_of_nhds.1, hv⟩

/-- Over ℝ, a² + b² = 0 gives a = b = 0, which contradicts b c ≠ a d. -/
theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex Complex.hasStrictDerivAt_sin
    Complex.hasStrictDerivAt_cos

end

end OSR.Rubi
