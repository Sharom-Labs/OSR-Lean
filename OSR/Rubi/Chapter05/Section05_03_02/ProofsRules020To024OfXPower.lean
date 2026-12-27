module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTangent
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs (core v2 layout, docs/core-v2.md) -/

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

theorem Section05_03_02.intValue_neg_one_add_neg_one_in_section_05_03_02 : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15604
  description := "RUBI 5.3.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#16"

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
attribute [local simp] _root_.OSR.Rubi.Section05_03_02.intValue_neg_one_add_neg_one_in_section_05_03_02

set_option maxHeartbeats 1400000 in
theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.body (leftSummandOrSelf rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.result)
    ((rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hN2 : intValue? (2*(kn:ℝ))=some (2*kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have hMN : intValue? ((km:ℝ)+(kn:ℝ))=some (km+kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have hd : env "d" ≠ 0 := by assumption
  have hdN := zpow_ne_zero kn hd
  have hTm : km<0 → t≠0 := by intro h; tauto
  have hTn : kn<0 → t≠0 := by intro h; tauto
  have hL : km<0 → env "d"*t≠0 := fun h => mul_ne_zero hd (hTm h)
  have hTS : km+kn<0 → env "d"≠0 ∧ t≠0 := by
    intro h
    refine ⟨hd,?_⟩
    by_cases hm : km<0
    · exact hTm hm
    · exact hTn (by omega)
  have hplus : (1:ℝ) + (env "c")^2*(t^kn)^2 ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en, hN2, hMN, Toolkit.real_zpow_two_mul]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, mul_zpow_add_eq (env "d") t km kn hd hTm hTn]
    generalize (env "d"*t)^km=P
    by_cases hn0 : kn=0
    · subst kn
      simp
      field_simp [*]
    · have hw : t^kn=t^(kn-1)*t := zpow_eq_zpow_pred_mul_self (by intro h; exact hTn (by omega))
      rw [hw]
      have ht0 : t≠0 := by
        intro hz
        subst t
        simp [zero_zpow _ hn0] at *
      have hW0 := zpow_ne_zero (kn-1) ht0
      generalize t^(kn-1)=W at hW0 ⊢
      generalize (env "d")^kn=D at hdN ⊢
      have hq : 1 + env "c"^2*(W*t)^2 ≠ 0 := by positivity
      have hq' : 1 + (env "c"*(W*t))^2 ≠ 0 := by positivity
      have hc : env "c"≠0 := by assumption
      have hqInv : 1 + ((W*t)⁻¹*(env "c")⁻¹)^2 ≠ 0 := by positivity
      field_simp [*]
      ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.2 #16: rewriting as another integral. -/
theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.conditions
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.body rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.result
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * P.pow x (2 * n) = 0 ∨ P.powDefined
    (1 + c ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi, hbi] with x hba hbb hbc hbd hbdi hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹)
    (atc.arctan _ hbd.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbd hbdi hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (c * W5)⁻¹ ^ 2 = (1 + c ^ 2 * W5 ^ 2) * ((c * W5) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W5 ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * W5 ^ 2 = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_real : rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.2 #19: rewriting as the same integral. -/
theorem rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.conditions
      rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.body rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.result
      rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_real : rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_complex : rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.3.2 #20: rewriting as the same integral. -/
theorem rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.conditions
      rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.body rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.result
      rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_real : rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_complex : rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
