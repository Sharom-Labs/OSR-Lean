module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem Section05_03_04.intValue_neg_one_add_neg_one_in_section_05_03_04 : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0)]
  priority := 9708
  description := "RUBI 5.3.4 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#81"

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
attribute [local simp] _root_.OSR.Rubi.Section05_03_04.intValue_neg_one_add_neg_one_in_section_05_03_04

set_option maxHeartbeats 2000000 in
theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result))
    ((rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, Real.sqrt_eq_zero', em, ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hfact : env "d"+env "e"*t^2 = env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have hD : 1+(env "c")^2*t^2≠0 := by positivity
  have hD' : 1+(env "c"*t)^2≠0 := by positivity
  have hmpos : 1<km := by exact_mod_cast g2
  have hppos : 0<kp := by exact_mod_cast g1
  have hR : 0 < env "d"+env "e"*t^2 := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, Real.sqrt_eq_zero', em, ep]
  case refine_9 =>
    have hx1 : (env "f"*t)^(km-1) = (env "f"*t)^(km-2)*(env "f"*t) := by
      convert real_zpow_add_one_of_neg_imp_ne_zero (x:=(env "f"*t)) (m:=km-2) (by omega) using 2; omega
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "f"*t)) (k:=km) (by omega), hx1, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arctan (env "c"*t))) (k:=kp) (by omega)]
    simp only [show km + -2 = km-2 by omega]
    generalize hP : (env "f"*t)^(km-2)=P
    generalize (env "a"+env "b"*Real.arctan (env "c"*t))^(kp-1)=U
    generalize (env "a"+env "b"*Real.arctan (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=R at hR0 hRsq ⊢
    field_simp [*]
    rw [g0] at hRsq ⊢
    ring_nf
    have hP' : (env "f"*t)^(-2+km)=P := by rw [show -2+km=km-2 by omega,hP]
    invSimp [hRsq, hP']
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #81: splitting into two integrals. -/
theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArctanDerivativeLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #80: splitting into two integrals. -/
theorem rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.conditions
      rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.body rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.result
      rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, ho2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy_holds_real : rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy_holds_real_integer_exponents : rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents
