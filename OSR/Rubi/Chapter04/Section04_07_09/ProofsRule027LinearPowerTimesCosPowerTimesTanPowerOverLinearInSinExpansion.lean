module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules019To031OfLinearPowerByExpansion
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9120
  description := "rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:27" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#27"

/-- **4.7.9 #27** with `b ≠ 0`, `n ≠ 0`, `p ≠ 0`: `cos tan = sin` splits `cos tan / (a + b sin)`.** -/
theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    ReductionHolds I "x" rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : j ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, h_n, hz] at h
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hp_p : l ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, h_p, hz] at h
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
      first | done | grind
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ (l + ((-1) * 1))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1)))) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ (l + ((-1) * 1))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.sin (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body = ((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.sin (env "c" + (env "d" * t))))⁻¹) := by
      simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result) =
        fun w => (((1 * (env "b")⁻¹) * Φ "I1" w) + ((((-1) * env "a") * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : j < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    have hs_l : I.cos (env "c" + env "d" * t) ^ l = I.cos (env "c" + env "d" * t) ^ (l - 1) * I.cos (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : l < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    rw [hs_j, hs_l, show j + -1 * 1 = j - 1 by ring, show l + -1 * 1 = l - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize I.cos (env "c" + env "d" * t) ^ (l - 1) = Cp1
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1 * Cp1) * ((-ai) * hAA + (I.sin (env "c" + env "d" * t) * Ai) * haa - Ai * hts)

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := p + -1 * 1) (r := P.pow (I.cos (c + d * x)) p * (I.cos (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos (c + d * x)) p * P.pow (e + f * x) m * P.pow (I.tan (c + d * x)) n)) / (I.tan (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.tan_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.tan (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
