module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.conditions Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arctan "p" (Toolkit.linearExpression "c" "d"))
    (Toolkit.powerOfAPlusBTimesFunction .arctan "p" (.var "c")) (by decide) (by simp [Toolkit.powerMOfLinearEF, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  simp [Toolkit.powerOfAPlusBTimesFunction, Toolkit.linearExpression, Defined, eval, hd]

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_real_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.Holds .real :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_complex_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.Holds .complex :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section05_03_05.real_intValue_neg_one_sub_one : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15610
  description := "RUBI 5.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:8" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#8"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_03_05.real_intValue_neg_one_sub_one

set_option maxHeartbeats 1400000 in
theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.body (leftSummandOrSelf rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.result)
    ((rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em] at g4
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep]
  case refine_6 =>
    have hL : km<0 → (env "e"+env "f"*t)≠0 := by assumption
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL]
    generalize (env "e"+env "f"*t)^km=P
    have hp : 0<kp := by exact_mod_cast g1
    have hB := zpow_eq_zpow_pred_mul_self (x:=env "a"+env "b"*Real.arctan ((env "c"+env "d"*t)⁻¹)) (k:=kp) (by omega)
    rw [hB]
    generalize (env "a"+env "b"*Real.arctan ((env "c"+env "d"*t)⁻¹))^(kp-1)=U
    generalize (env "a"+env "b"*Real.arctan ((env "c"+env "d"*t)⁻¹))=V
    generalize env "c"+env "d"*t=J at *
    have hJ : 1+J^2≠0 := by positivity
    have hJ' : 1+(J⁻¹)^2≠0 := by positivity
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19093
  description := "RUBI 5.3.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.5 #9: rewriting as another integral. -/
theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hd⟩ := hcs
  have ha (x : 𝕜) : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * x) * d⁻¹ = e + f * x := by
    field_simp
    ring
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t),
      P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    Toolkit.nhds_affine hd (by simpa only [ha] using hba)
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined x := Toolkit.nhds_affine hd hbb
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan x) p :=
    Toolkit.nhds_affine hd hbc
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  simp only [ha]
  field_simp

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 5.3.5 #9: rewriting as another integral. -/
theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.conditions
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.result
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF, Toolkit.linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.arctan c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.arctan c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_real : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.HoldsForAllExponents .real :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_complex : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
