module

public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

def Section03_02_02.leftFactor : Expr → Expr
  | .app2 .mul k _ => k
  | k => k

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate : CalculusRule where
  id := "integration.rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "n", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .int (.var "m"),
    .ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)]
  priority := 3780
  description := "RUBI 3.2.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:16" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1200000 in
theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate_holds_real_integer_exponents : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.conditions rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.body rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.result rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.integrals
  refine scaled_rewriting_holds_with_definedness (I := FieldInterpretation.real) _ (rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.integrals[0]!.2) (Section03_02_02.leftFactor rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.result) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hm] at h
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hn] at h
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hp] at h
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g1
  have g3 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have fac (w : ℝ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g0 + w*g1
  have powfac (w : ℝ) := congrArg (fun y : ℝ => y^m) (fac w)
  have powfac' (w : ℝ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℝ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g3 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g3 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℝ) (hw : Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Section03_02_02.leftFactor, Defined, eval, hm, hn, hp, i2, im1]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw ⊢
    tauto
  · trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, eval, Section03_02_02.leftFactor, hm, hn, hp, i2, im1]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g3; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

set_option maxHeartbeats 1200000 in
theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate_holds_complex_integer_exponents : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.conditions rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.body rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.result rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.integrals
  refine scaled_rewriting_holds_with_definedness (I := FieldInterpretation.complex) _ (rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.integrals[0]!.2) (Section03_02_02.leftFactor rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.result) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hm] at h
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hn] at h
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hp] at h
  have im1 : FieldInterpretation.complex.toInt? (-1:ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.complex.toInt? (2:ℂ) = some 2 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g1
  have g3 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have fac (w : ℂ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g0 + w*g1
  have powfac (w : ℂ) := congrArg (fun y : ℂ => y^m) (fac w)
  have powfac' (w : ℂ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℂ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g3 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g3 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℂ) (hw : Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Section03_02_02.leftFactor, Defined, eval, hm, hn, hp, i2, im1]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw ⊢
    tauto
  · trigSimp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, eval, Section03_02_02.leftFactor, hm, hn, hp, i2, im1]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g3; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with non-degeneracy conditions (numerically checked) -/
def rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "n", "p", "m", "mn"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .int (.var "m"),
    .ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)]
  priority := 5570
  description := "RUBI 3.2.2 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:17" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#17"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1200000 in
theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate_holds_real_integer_exponents : rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.conditions rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.body rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.result rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.integrals
  refine scaled_rewriting_holds_with_definedness (I := FieldInterpretation.real) _ (rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.integrals[0]!.2) (Section03_02_02.leftFactor rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.result) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, Defined, eval, hm] at h
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, Defined, eval, hn] at h
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, Defined, eval, hp] at h
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g3 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have g4 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g4
  have g6 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, i2, im1] at g6
  have hmn : FieldInterpretation.real.toInt? (env "mn") = some (-n) := by
    apply (FieldInterpretation.real.toInt?_eq _ _).mpr
    rw [Int.cast_neg, ← (FieldInterpretation.real.toInt?_eq _ _).mp hn]
    linear_combination g0
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate])
  simp [Condition.Holds, Defined, eval] at gn
  have npos : 0 < n := by
    change (0:ℝ) < env "n" at gn; rw [(FieldInterpretation.real.toInt?_eq _ _).mp hn] at gn; exact_mod_cast gn
  have fac (w : ℝ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g3 + w*g4
  have powfac (w : ℝ) := congrArg (fun y : ℝ => y^m) (fac w)
  have powfac' (w : ℝ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℝ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g6 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g6 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℝ) (hw : Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, Section03_02_02.leftFactor, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg] at hw ⊢
    have hv : env "c"+env "d"*w ≠ 0 := by clear * - hw npos; tauto
    have hpV := zpow_ne_zero n hv
    clear * - hw dd hpV npos
    tauto
  · trigSimp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, eval, Section03_02_02.leftFactor, hm, hn, hp, i2, im1, hmn, zpow_neg]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g6; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_complex_integer_exponents : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0))]
    (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting, rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h2 := h (.int (.var "m")) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      obtain ⟨-, n2, h2⟩ := h2
      replace h2 := (intValue?_eq_some_iff _ _).1 h2
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h2
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h2, FieldInterpretation.complex] at h0 h1 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_real_integer_exponents : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0))]
    (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting, rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h2 := h (.int (.var "m")) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting])
      obtain ⟨-, n2, h2⟩ := h2
      replace h2 := (intValue?_eq_some_iff _ _).1 h2
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h2
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h2, FieldInterpretation.real] at h0 h1 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real_integer_exponents : rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0))]
    (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting])
      have h2 := h (.int (.var "m")) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting])
      obtain ⟨-, n2, h2⟩ := h2
      replace h2 := (intValue?_eq_some_iff _ _).1 h2
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h2
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h2, FieldInterpretation.real] at h0 h1 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate_holds_real_integer_exponents
