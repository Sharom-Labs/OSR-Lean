module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsCosecantAtNegativeScale
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_01Rule004CscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_01Rule004CscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_01Rule004CscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4"
  shape := .antideriv; x := "x"
  body := (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arctanh (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13373
  description := "RUBI 4.5.1.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_05_01_01.neg_one_lt_cos_and_lt_one_of_sin_ne_zero {u : ℝ} (h : Real.sin u ≠ 0) :
    -1 < Real.cos u ∧ Real.cos u < 1 := by
  have hs : 0 < Real.sin u ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  have hc : Real.cos u ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq u]
  exact abs_lt.mp (sq_lt_one_iff_abs_lt_one _ |>.mp hc)

theorem rubi04_05_01_01Rule004CscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule004CscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_01_01Rule004CscClosedFormNondegenerate.conditions rubi04_05_01_01Rule004CscClosedFormNondegenerate.body
    rubi04_05_01_01Rule004CscClosedFormNondegenerate.result
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_01Rule004CscClosedFormNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_05_01_01Rule004CscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := Section04_05_01_01.neg_one_lt_cos_and_lt_one_of_sin_ne_zero (hD w hw)
    simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd, h.1, h.2]
  · have hs := hD t hF.self_of_nhds
    have hcm := Section04_05_01_01.neg_one_lt_cos_and_lt_one_of_sin_ne_zero hs
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_01Rule004CscClosedFormNondegenerate.result) =
        fun w => -Real.artanh (Real.cos (env "c" + env "d" * w)) * (env "d")⁻¹ := by
      funext w; simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun]
    have h := (((Toolkit.hasDerivAt_artanh_of_mem hcm.1 hcm.2).comp t
      ((Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t))).neg.mul_const
      (env "d")⁻¹)
    refine h.congr_deriv ?_
    have h1 : 1 - Real.cos (env "c" + env "d" * t) ^ 2 = Real.sin (env "c" + env "d" * t) ^ 2 := by
      rw [Real.cos_sq']; ring
    rw [h1]
    simp [rubi04_05_01_01Rule004CscClosedFormNondegenerate, eval, FieldInterpretation.real, RealFunctions.csc]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_05_01_01.real_powDefined_inv {u p : ℝ} (h : PowerExtension.real.powDefined u p) :
  PowerExtension.real.powDefined u⁻¹ p :=
  h.elim (fun h => Or.inl (inv_pos.2 h)) fun ⟨h, hk⟩ => Or.inr ⟨inv_ne_zero h, hk⟩

/-- 4.5.1.1 #6: the prefactor is locally constant. -/
theorem rubi04_05_01_01Rule007CscPowerRewriting_holds_real : rubi04_05_01_01Rule007CscPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_01_01Rule007CscPowerRewriting.conditions
    rubi04_05_01_01Rule007CscPowerRewriting.body rubi04_05_01_01Rule007CscPowerRewriting.result
      rubi04_05_01_01Rule007CscPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_05_01_01Rule007CscPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2⟩ := hF
  simp only [fc.csc_eq] at *
  have b0 : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h2.self_of_nhds)
  have h3 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b⁻¹ * FieldInterpretation.real.sin (c + d * x)) n :=
    h2.mono fun x h => by
      have h := Section04_05_01_01.real_powDefined_inv h
      rwa [mul_inv, inv_inv] at h
  simp only [mul_comm (FieldInterpretation.real.sin _) b⁻¹]
  have h4 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b⁻¹ * FieldInterpretation.real.sin (c + d * x)) (n + -1) :=
    h3.mono fun x h => K.defined_add_neg_one h
  have h5 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * (FieldInterpretation.real.sin (c + d * x))⁻¹) (n + -1) :=
    h2.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨Or.inl b0, h3⟩, h3.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩,
    fun Φ h => ⟨⟨⟨h1, h5⟩, Or.inl b0, h4⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (c + d * v))
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul d).const_add c))
    h4.self_of_nhds h5.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (b⁻¹ * _) (n + -1))] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ h3.self_of_nhds
  have n2 := K.ne_zero _ _ h2.self_of_nhds
  have n3 := K.ne_zero _ _ h3.self_of_nhds
  have s0 : FieldInterpretation.real.sin (c + d * t) ≠ 0 := right_ne_zero_of_mul n3
  rw [K.pow_add_neg_one _ n2, K.pow_add_neg_one _ n3]
  generalize PowerExtension.real.pow (b⁻¹ * FieldInterpretation.real.sin (c + d * t)) n = W at n1 ⊢
  generalize PowerExtension.real.pow (b * (FieldInterpretation.real.sin (c + d * t))⁻¹) n = V
  field_simp

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_01_01Rule006CscPowerRewritingNondegenerate : CalculusRule := { rubi04_05_01_01Rule006CscPowerRewriting with
  id := rubi04_05_01_01Rule006CscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.var "b") (.int 0))] }

theorem rubi04_05_01_01Rule006CscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.conditions rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.body
        rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.result rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_01Rule006CscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_01Rule006CscPowerRewritingNondegenerate, rubi04_05_01_01Rule006CscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have Ho1 := hc
  obtain ⟨H1, H2⟩ := hF
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (c + d * x) * h)
  have hc1 : PowerHasValue P (b) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (I.sin (c + d * x)) n ((P.pow (b * I.fn .csc
      (c + d * x)) n)⁻¹ * P.pow b n) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hc1).congr
      (by have hz0 : b ≠ 0 := hn1; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := I.sin (c + d * x)) (e := n) (r := (P.pow (b * I.fn .csc
      (c + d * x)) n)⁻¹ * P.pow b n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * I.fn .csc (c + d * x)) (e := n + -1) (r := P.pow (b * I.fn .csc
      (c + d * x)) n * (b * I.fn .csc (c + d * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1) (r := (P.pow (b * I.fn .csc
      (c + d * x)) n)⁻¹ * P.pow b n * (I.sin (c + d * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩,
      hp1.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow b n * d * n * ψ)) (L.fn.cot_csc (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow b n * I.cos (c + d * x) * I.fn .csc
      (c + d * x) * d * n * ψ)) / I.sin (c + d * x)) (L.fn.sin_csc (c + d * x)) ?_
  have hsd1 := S.scale (b) (b * I.fn .csc (c + d * x)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx1 : P.pow (b * I.fn .csc (c + d * x)) n ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow b n ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx4 : I.sin (c + d * x) ≠ 0 := (L.fn.csc_ne _ H1)
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize P.pow (b * X1) n = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize P.pow b n = X4 at *
  generalize I.fn .cot (c + d * x) = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize X4 = X7 at *
  field_simp
  ring

theorem rubi04_05_01_01Rule006CscPowerRewritingNondegenerate_holds_real : rubi04_05_01_01Rule006CscPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_05_01_01Rule006CscPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_01Rule004CscClosedForm_holds_real_integer_exponents : rubi04_05_01_01Rule004CscClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule004CscClosedFormNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule004CscClosedForm, rubi04_05_01_01Rule004CscClosedFormNondegenerate]) (by simp)
    rubi04_05_01_01Rule004CscClosedFormNondegenerate_holds_real_integer_exponents

section

set_option linter.unusedSimpArgs false

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.5.1.1 #4, off the branch cuts of arctanh(cos(c + d x)) -/
def rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4"
  shape := .antideriv; x := "x"
  body := (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arctanh (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 13373
  description := "RUBI 4.5.1.1 #4, off the branch cuts of arctanh(cos(c + d x))"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:4" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#4"

/-- The heads `rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.conditions rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.body rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts] at hc
  have hv := hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "c") (show env "d" ≠ 0 from hc)
  simp only [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts], (hv.const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts]⟩
  · exact ⟨.of_forall fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts], ((hv.const_mul (show (-1 : ℂ) ≠ 0 by norm_num)).const_add 1).congr fun v => by slope_values [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts]⟩

/-- Instance: `c = π/2` and `d = 1`, near `x = 0`. -/
theorem rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.heads rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.body rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.offCutComplex) rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_01_01Rule004CscClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d at *
  have L := InterpretationLaws.complexWithHeads E
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ≠ 0 := L.fn.csc_ne _ hF.self_of_nhds
  have hA : ∀ z : ℂ, 1 + z ∈ Complex.slitPlane → 1 + -z ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z :=
    fun z h1 h2 => ⟨h1, by rwa [sub_eq_add_neg]⟩
  have hl : HasDerivAt (fun v : ℂ => c + d * v) d t := (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  have D := ((HasDerivAt.comp t (h := fun v => (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * v))
    (ic.hasDerivAt_arctanh _ (hA _ hC.1.self_of_nhds hC.2.self_of_nhds)) ((L.fn.cos (c + d * t)).comp t hl)).mul_const d⁻¹).neg
  refine ⟨⟨(hC.1.and hC.2).mono fun v hv => hA _ hv.1 hv.2, .inl hcs⟩, D.congr_deriv ?_⟩
  have q := L.fn.sq (c + d * t)
  have e : 1 + -(FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * t) ^ 2 = (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ^ 2 := by linear_combination -q
  rw [e, L.fn.csc_eq]
  field_simp

end OSR.Rubi

end

/-- At `b=-1`, `c=-π/2`, `d=1` and `n=1/2` the real residual is undefined near zero. -/
theorem OSR.Rubi.rubi04_05_01_01Rule006CscPowerRewriting_not_holds_real :
    ¬ rubi04_05_01_01Rule006CscPowerRewriting.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule006CscPowerRewriting_negative_scale_counterexample
