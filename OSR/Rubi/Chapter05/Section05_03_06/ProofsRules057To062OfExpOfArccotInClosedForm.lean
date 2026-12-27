module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three

theorem Section05_03_06.real_intValue_neg_one_sub_one : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int (-1))))
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int 0)]
  priority := 15612
  description := "RUBI 5.3.6 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#60"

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Rubi.Section05_03_06.real_intValue_neg_one_sub_one

set_option maxHeartbeats 1400000 in
theorem rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate_holds_real_integer_exponents : rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.Holds .real := by
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.body rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.result ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp < 0 → env "c"+env "d"*t^2 ≠0 := by assumption
  have ha : env "a" ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by assumption
  have ht : t ≠ 0 := by assumption
  have hG : env "c"+env "d"*t^2≠0 := by
    rw [g0, show env "c" + env "a"^2*env "c"*t^2 = env "c"*(1+(env "a"*t)^2) by ring]
    exact mul_ne_zero hc (by positivity)
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep]
  case refine_3 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP]
    generalize (env "c"+env "d"*t^2)^kp=P
    generalize Real.exp (env "n"*Real.arctan (t⁻¹*(env "a")⁻¹))=E
    have hD : 1+(t⁻¹*(env "a")⁻¹)^2≠0 := by positivity
    have hD' : (env "a")^2*t^2+1≠0 := by positivity
    have pp : (kp:ℝ)=(env "n")^2/2-1 := by linarith only [g1]
    simp only [g0,pp]
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0)]
  priority := 15606
  description := "RUBI 5.3.6 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#55"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.conditions rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.body
    rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.result
  intro env hc t hF
  have hW : env "a" * env "c" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))
      (by simp [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "d" = env "a" ^ 2 * env "c" := by
    have h := hc (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")))
      (by simp [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨ha, hcz⟩, hn⟩ := hW'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.body →
      w ≠ 0 := by
    intro w h
    simp [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, ha, hcz, hn, hD w hw]
  · have ht := hD t hF.self_of_nhds
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.result) =
        fun w => -Real.exp (env "n" * Real.arctan (env "a" * w)⁻¹) *
          (env "a" * env "c" * env "n")⁻¹ := by
      funext w; simp [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate.body =
        Real.exp (env "n" * Real.arctan (env "a" * t)⁻¹) * (env "c" + env "d" * t ^ 2)⁻¹ := by
      simp [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hat : env "a" * t ≠ 0 := mul_ne_zero ha ht
    have hA := ((Real.hasDerivAt_arctan' _).comp t
      (((hasDerivAt_id' t).const_mul (env "a")).inv hat)).const_mul (env "n")
    refine ((hA.exp).neg.mul_const _).congr_deriv ?_
    rw [hrel]
    simp only [Function.comp_apply, Pi.inv_apply]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.6 #60: closed form. -/
theorem rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.conditions
      rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.body rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, he2, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (a * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (a * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + a ^ 2 * c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + a ^ 2 * c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => n * I.arctan ((a * v)⁻¹)) (fc.exp _)
    ((hasDerivAt_fun_comp (f := fun v => (a * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).congr_deriv
    ?_
  have hp1 : P.pow (c + a ^ 2 * c * t ^ 2) (p + 1) = P.pow (c + a ^ 2 * c * t ^ 2) p *
    (c + a ^ 2 * c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 hp1
  generalize P.pow (c + a ^ 2 * c * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.arctan ((a * t)⁻¹))
  generalize I.exp (n * I.arctan ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + a ^ 2 * c * t ^ 2) p = W2 at *
  generalize I.arctan ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (a * t)⁻¹ ^ 2 = (1 + a ^ 2 * t ^ 2) * ((a * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : c + a ^ 2 * c * t ^ 2 = c * (1 + a ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + a ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + a ^ 2 * t ^ 2 = zW at *
  generalize hw1 : n ^ 2 + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate_holds_real : rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real TrigAndExpLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

