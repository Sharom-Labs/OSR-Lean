module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.LinearCombinationNear
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_01_02Rule005TwoLinearPowersRewriting.conditions rubi01_01_01_02Rule005TwoLinearPowersRewriting.body rubi01_01_01_02Rule005TwoLinearPowersRewriting.result rubi01_01_01_02Rule005TwoLinearPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_01_02Rule005TwoLinearPowersRewriting])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^2)))=(env "a"+(env "b"*z))*(env "c"+(env "d"*z)) := by
    linear_combination -z*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm,i2,i3,i4] at hz
    normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm,i2,i3,i4,factor,mul_zpow]

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_real_integer_exponents : rubi01_01_01_02Rule005TwoLinearPowersRewriting.Holds .real := rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_complex_integer_exponents : rubi01_01_01_02Rule005TwoLinearPowersRewriting.Holds .complex := rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.2 #1 when b (m + 2) ≠ 0 -/
def rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 0)]
  priority := 7040
  description := "RUBI 1.1.1.2 #1 when b (m + 2) ≠ 0"
  provenance := Section01_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.2 #1** with `b (m + 2) ≠ 0`. -/
theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.conditions rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body
      rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result := by
  intro env hc t hF
  have hbm : env "b" * (env "m" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 0))
      (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" + -1 * env "b" * env "c" * (env "m" + 2) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0))
      (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, Defined, eval, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body ↔
      (k < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, Defined, eval, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result ↔
      (k + 1 < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, Defined, eval, hk1, Toolkit.toInt_neg_one, hbm]
  have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result =
      env "d" * w * (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 2))⁻¹ := by
    intro w
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, eval, hk1, Toolkit.toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body =
      (env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) := by
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, eval, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hne0 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w) ^ (k + 1) *
          (env "b" * (env "m" + 2))⁻¹ from funext hE]
    refine ((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (k + 1) _ hne)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def]
    rw [add_sub_cancel_right, Toolkit.zpow_add_one_of _ _ hne0]
    rw [hmk] at hbm heq ⊢
    generalize (env "a" + env "b" * t) ^ k = P
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbm]
    linear_combination P * heq

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.16.1 #1: the integral has one term when `a d = b c (m + 2)`. -/
theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.conditions
      rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body
      rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hb, hm⟩ := hcs
  have hA0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨⟨hF.mono fun x h => K.defined_add_one h, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (K.hasDerivAt_affine_pow_div
    (K.defined_add_one hF.self_of_nhds))).mul_const _).congr_deriv ?_
  have hc : c = a * d * (b * (m + 2))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hb hm)]
    linear_combination -hrel
  rw [K.pow_add_one m hA0, hc]
  field_simp
  ring

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_real : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_complex : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #5: `(a + b x)^m (c + d x)^m = (a c + b d x^2)^m` when `b c + a d = 0`. -/
theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule005TwoLinearPowersRewriting.conditions rubi01_01_01_02Rule005TwoLinearPowersRewriting.body
      rubi01_01_01_02Rule005TwoLinearPowersRewriting.result rubi01_01_01_02Rule005TwoLinearPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule005TwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product a c b d x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_real : rubi01_01_01_02Rule005TwoLinearPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_complex : rubi01_01_01_02Rule005TwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_mul_pow_of_opposite_linears

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.conditions rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.body rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.result rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + a * d / c * x) (e := (k1 : 𝕜)) (r := a ^ k1 * (c + d * x) ^ k1
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + a * d / c * x = a * (c + d * x) * c ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H5)
  have hp2 := L.pow_eq_of_zpow_eq (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n) (r := P.pow (c + d * x) n * (c + d
      * x) ^ k1) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨H6, hp2.1⟩, ?_⟩
  ring

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_real : rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_off_all_cuts : rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.HoldsOffAllCuts .complex := rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_complex : rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.conditions rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.body rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.result rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, ⟨H1, Hg1⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (a * d / c * d⁻¹)) := by
    refine Or.inr ?_
    · rw [show a * d / c * d⁻¹ = (a * d / c * d⁻¹) by (field_simp)]
      exact Hg1
  have hs_1 : a + a * d / c * x = (a * d / c * d⁻¹) * ((c + d * x)) := by field_simp
  have hk1 := L.scale (a * d / c * d⁻¹) ((c + d * x)) m hc_1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (a + a * d / c * x) m ∧ P.pow (a + a * d / c * x) m = P.pow (a * d / c
      * d⁻¹) m * P.pow (c + d * x) m :=
      ⟨H9, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := m + n) (r := P.pow (c + d * x) m * P.pow (c + d
      * x) n) 1 1 0 hk1.2.1 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨H7, hk1.1⟩, ?_⟩
  ring

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_real : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_complex : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
