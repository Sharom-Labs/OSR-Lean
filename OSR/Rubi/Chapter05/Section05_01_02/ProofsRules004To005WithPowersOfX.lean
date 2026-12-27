module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.StatedRules003To016
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_01.Lemmas
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9533
  description := "RUBI 5.1.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n.m#3"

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

set_option maxHeartbeats 1400000 in
theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.body (leftSummandOrSelf rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result)
    ((rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hnpos : 0<kn := by exact_mod_cast g1
  have hL : km<0 → (env "d"*t) ≠ 0 := by intro h; simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    generalize (env "d"*t)^km=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate : CalculusRule :=
  { rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution with
    id := rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.id ++ "Nondegenerate"
    body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .arccos (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "x"))))) (Toolkit.variableExpression "n")) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression
      (-1))))
    result := (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "osrIntegral1"))
    integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "n")) (.app1 .tan (Toolkit.variableExpression
      "x"))))]
    substs := [("osrIntegral1", (.app1 .arccos (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "x"))))]
    conditions := [(Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate.body (rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate.substs[0]!).2 (Section05_01.leftFactorOrSelf rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate])
    simpa [Condition.Holds,Defined,eval] using g
  have ng := guards (.int (.var "n")) (by simp [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate,rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at ng
  obtain ⟨n, hn⟩ := ng
  have np := guards (.gt (.var "n") (.int 0)) (by simp [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate,rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at np
  have nz : ¬ n < 0 := by
    have eq := (intValue?_eq_some_iff _ _).1 hn
    rw [eq] at np
    exact_mod_cast not_lt_of_ge np.le
  normalise [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitutionNondegenerate,rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution,Section05_01.leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hn,nz] at source ⊢
  let c := env "c"
  have bound : ∀ᶠ w in 𝓝 t, -1 ≤ c*w ∧ c*w ≤ 1 := source.1.1.and source.1.2
  obtain ⟨hl,hu⟩ := Section05_01.neg_one_lt_mul_and_lt_one_of_eventually_le hc bound
  let y := Real.arccos (c*t)
  have ht : t ≠ 0 := source.2.self_of_nhds
  have cy : Real.cos y = c*t := Real.cos_arccos hl.le hu.le
  have cn : Real.cos y ≠ 0 := cy ▸ mul_ne_zero hc ht
  have p : 0 < 1-(c*t)^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1+c*t)]
  have sy := Real.sin_arccos (c*t)
  have sn : Real.sin y ≠ 0 := by change Real.sin (Real.arccos _) ≠ 0; rw [sy]; exact (Real.sqrt_pos.mpr p).ne'
  have dc := (Real.hasDerivAt_arccos (ne_of_gt hl) (ne_of_lt hu)).comp t ((hasDerivAt_id' t).const_mul c)
  refine ⟨source.1, Real.continuous_cos.continuousAt.eventually_ne cn, _, dc, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.cos_arccos hl.le hu.le, sy]
  dsimp only [c] at *
  have rootnz := (Real.sqrt_pos.mpr p).ne'
  generalize he : Real.sqrt (1-(env "c"*t)^2) = S at rootnz ⊢
  field_simp [hc,ht,rootnz]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.2 #3: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.conditions
      rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.body rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result
      rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_off_all_cuts : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_complex : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_complex : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real_integer_exponents : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real_integer_exponents
