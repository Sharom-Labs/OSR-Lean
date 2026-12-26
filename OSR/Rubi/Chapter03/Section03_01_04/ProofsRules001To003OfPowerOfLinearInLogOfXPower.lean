module

public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.1 (a+b log(c x^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.gt (.var "p") (.int (0)), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 2793
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_1_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.1 (a+b log(c x^n))^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 2794
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_3_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.var "d") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int (1)))) (.int (1))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "r"]
  priority := 2812
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionCopy : CalculusRule where
  id := "integration.release4173_3_2_1_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "n", "p"]
  priority := 3019
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionCopy : CalculusRule where
  id := "integration.release4173_3_2_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int (0)), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "mn", "n", "p"]
  priority := 3020
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.conditions rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.body rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals := by
  intro env hc t hF
  have hmq := (hc (.eq (.var "m") (.var "q")) (by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting])).2.2
  simp [eval] at hmq
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, hkq] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, hkp] at h
  have key : ∀ w : 𝕜, w ≠ 0 → w ^ kq * (env "d" + env "e" * w⁻¹) ^ kq = (env "e" + env "d" * w) ^ kq :=
    fun w hw => by rw [← mul_zpow]; congr 1; field_simp; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp] at hw ⊢
    have hw0 : w ≠ 0 := by tauto
    refine ⟨fun hk h0 => ?_, by tauto⟩
    have h1 : env "d" + env "e" * w⁻¹ = 0 := by
      rw [show env "d" + env "e" * w⁻¹ = (env "e" + env "d" * w) * w⁻¹ by field_simp; ring,
        h0, zero_mul]
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, assignmentWithIntegralValues]
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht0 : t ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I] at h
      tauto
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp]
    exact Or.inl (key t ht0).symm

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_real_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.Holds .real := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_complex_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.Holds .complex := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.conditions rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.body rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.result rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.integrals := by
  intro env hc t hF
  have hmq := (hc (.eq (.var "m") (.var "q")) (by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU])).2.2
  simp [eval] at hmq
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, hkq] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, hkp] at h
  have key : ∀ w : 𝕜, w ≠ 0 → w ^ kq * (env "d" + env "e" * w⁻¹) ^ kq = (env "e" + env "d" * w) ^ kq :=
    fun w hw => by rw [← mul_zpow]; congr 1; field_simp; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp] at hw ⊢
    have hw0 : w ≠ 0 := by tauto
    refine ⟨fun hk h0 => ?_, by tauto⟩
    have h1 : env "d" + env "e" * w⁻¹ = 0 := by
      rw [show env "d" + env "e" * w⁻¹ = (env "e" + env "d" * w) * w⁻¹ by field_simp; ring,
        h0, zero_mul]
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, assignmentWithIntegralValues]
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.integrals.map (·.1)) Φ "x" w)
        rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.result) = Φ "I1" := by
      funext w; simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht0 : t ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, Toolkit.toInt_neg_one I] at h
      tauto
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp]
    exact Or.inl (key t ht0).symm

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_real_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.Holds .real := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_complex_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.Holds .complex := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_of_laws_integer_exponents FieldInterpretation.complex

end

end OSR.Rubi
