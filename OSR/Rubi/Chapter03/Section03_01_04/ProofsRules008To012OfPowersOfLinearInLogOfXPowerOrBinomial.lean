module

public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import Mathlib.Data.String.Basic
import OSR.Toolkit.LogarithmProducts

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (opened : IsOpen {v | I.lnDefined v}) : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.HoldsIn I := by
  intro env guards t source
  have neg : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have cond := guards _ (show rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.conditions[0]! ∈ rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.conditions by simp [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution])
  norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, Condition.Holds, Defined, eval, neg] at cond
  obtain ⟨enn, j, hj⟩ := cond
  have origin := source.self_of_nhds
  norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, Defined, eval, neg] at origin
  obtain ⟨⟨⟨n, hn, _⟩, hlog⟩, ⟨r, hr, _⟩, ht, hden⟩ := origin
  simp only [hn,hr] at hlog hden
  have nval := (I.toInt?_eq _ _).1 hn
  have rval := (I.toInt?_eq _ _).1 hr
  have jval := (I.toInt?_eq _ _).1 hj
  have nz : (n : K) ≠ 0 := nval ▸ enn
  have product : r = n*j := by
    rw [nval,rval] at jval
    field_simp [nz] at jval
    exact_mod_cast (show (r:K) = (n:K)*(j:K) by linear_combination jval)
  have fibre : (t^n)^j = t^r := by rw [← zpow_mul, product]
  have htn : t^n ≠ 0 := zpow_ne_zero n ht
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards [source] with v hv
      norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, Defined, eval, neg, hn] at hv ⊢
      tauto
    · have hln : ∀ᶠ u in 𝓝 (t^n), I.lnDefined (env "c" * u) :=
        (show ContinuousAt (fun u : K => env "c" * u) (t^n) by fun_prop)
          (opened.mem_nhds hlog)
      have hd : ∀ᶠ u in 𝓝 (t^n), env "d" + env "e" * u^j ≠ 0 :=
        ((hasDerivAt_zpow j (t^n) (Or.inl htn)).continuousAt.const_mul _ |>.const_add _).eventually_ne (by rwa [fibre])
      change ∀ᶠ u in 𝓝 (substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t), Defined I (Function.update env "x" u) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals[0]!.2
      have center : substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t = t^n := by
        norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution,substitutedValueAt,eval,hn]
      rw [center]
      filter_upwards [hln, hd, (isOpen_ne.mem_nhds htn)] with u hlog' hden' hu
      norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution,Defined,eval,neg,hn,hj,enn,hlog',hu,hden']
  · intro Φ hΦ
    have d := hΦ _ (show rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals[0]! ∈ rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals by simp [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval I (Function.update env "x" (substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t)) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals[0]!.2) (substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t) at d
    have center : substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t = t^n := by norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution,substitutedValueAt,eval,hn]
    rw [center] at d
    norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, eval, neg, hj, fibre] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined, eval, neg, enn]
    · change HasDerivAt (fun v => eval I (assignmentWithSubstitutedIntegralValues I env ["I1"] rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs Φ "x" v) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.result) (eval I (Function.update env "x" t) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.body) t
      norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, neg, hn, hr]
      convert ((d.comp t (hasDerivAt_zpow n t (Or.inl ht))).const_mul (env "n")⁻¹) using 1
      · rw [nval]
        rfl
      · rw [nval]
        simpa [mul_inv_rev] using (Toolkit.logarithm_substitution_scale_identity (env "a" + env "b" * I.ln (env "c" * t^n)) _ t n ht nz hden).symm

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_real_integer_exponents : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.Holds .real := rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws_integer_exponents .real isOpen_Ioi

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_complex_integer_exponents : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.Holds .complex := rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws_integer_exponents .complex isOpen_ne

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_1_4_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 2598
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionCopy : CalculusRule where
  id := "integration.release4173_2_1_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  conditions := [.int (.var "p"), .gt (.int (0)) (.var "p"), .int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 2676
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  priority := 2816
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  conditions := [.gt (.var "q") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  priority := 2819
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionCopy : CalculusRule where
  id := "integration.release4173_3_3_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  priority := 2927
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionCopy : CalculusRule where
  id := "integration.release4173_3_2_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "q")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "s"), .gt (.var "s") (.int (0)), .ne (.var "m") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r", "s"]
  priority := 3068
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
