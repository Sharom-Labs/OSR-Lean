module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To081AndUnreleasedRules070To072AndVersion4_16Rules001To069
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_01_01_03.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion with NeQ[Power[f, 2], 0]; GtQ[m, 0]; GtQ[n, 0] -/
def rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.app2 .add (.var "m") (.var "n")),
    .gt (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .ne (.pow (.var "f") (.int 2)) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 9331
  description := "rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion with NeQ[Power[f, 2], 0]; GtQ[m, 0]; GtQ[n, 0]"
  provenance := Section01_01_01_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#53"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.conditions rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.body rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.result rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have heq0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq0
  have heq : 2 * env "b" * env "d" * env "e" - env "f" * (env "b" * env "c" + env "a" * env "d") = 0 := by
    linear_combination heq0
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate])
  have hA := hc (.ne (.pow (.var "f") (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hf0 : env "f" ≠ 0 := by
    intro h0; apply hA; simp [h0]
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by push_cast; simpa using gn)
  have em : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have en : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.body → (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, Defined, eval, hk_m, hk_n, hk0, hj0, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    first | exact h | exact h.2 | exact h.2.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have h1 := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em, em', en, en', hk1, hj1, Toolkit.toInt_two, Toolkit.toInt_neg_one, h1]
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hf0]
  · simp only [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hE0 := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ (k - 1) * (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, em, em', en, en']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t) ^ (k - 1) * (env "c" + env "d" * t) ^ (j - 1) * ((env "e" + env "f" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, em, em', en, en', Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.body = (env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ j * ((env "e" + env "f" * t) ^ 2)⁻¹ := by
      simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.result) =
        fun w => env "b" * env "d" * (env "f" ^ 2)⁻¹ * Φ "I1" w + (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f") * (env "f" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have key : env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) = env "b" * env "d" * (env "e" + env "f" * t) ^ 2 + (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f") := by
      linear_combination (-(env "e" + env "f" * t)) * heq
    rw [show (env "a" + env "b" * t) ^ k = (env "a" + env "b" * t) ^ (k - 1) * (env "a" + env "b" * t) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel],
      show (env "c" + env "d" * t) ^ j = (env "c" + env "d" * t) ^ (j - 1) * (env "c" + env "d" * t) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * t) ^ (k - 1) = Ak at key ⊢
    generalize (env "c" + env "d" * t) ^ (j - 1) = Cj at key ⊢
    field_simp
    first | linear_combination (Ak * Cj) * key | linear_combination (-(Ak * Cj)) * key | (trace_state; sorry)

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.Holds .real := rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.Holds .complex := rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.result rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.integrals := by
  intro env hc t hF
  have hE := (hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting])).2.2
  simp [eval] at hE
  have hnm := (hc (.eq (.var "n") (.var "m")) (by simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting])).2.2
  simp [eval] at hnm
  have key : ∀ w : 𝕜, env "a" * env "c" + env "b" * env "d" * w ^ 2 =
      (env "a" + env "b" * w) * (env "c" + env "d" * w) := fun w => by
    linear_combination (-w) * hE
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, Defined, eval, hkm, hnm] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, Defined, eval, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hnm, key w, not_or, hkm, hkp] at hw ⊢
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hnm, key t, hkm, mul_zpow]

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.Holds .real := rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.Holds .complex := rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

/-- 1.1.1.3 #49 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction_not_holds_real : ¬rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction h
    (by simp [rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
        Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #52: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated.body rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated.result
      rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `u^m` is defined and `m - n = k` is an integer, `u^n` is defined and
`u^m = u^n u^(m - n)`. -/
theorem Section01_01_01_03.rpow_eq_rpow_mul_rpow_sub_of_int_sub {u m n : ℝ} {k : ℤ} (hk : m + -n = k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, m = j) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, n = j) ∧ u ^ m = u ^ n * u ^ (m + -n) := by
  rcases h with hu | ⟨hu, j, rfl⟩
  · exact ⟨Or.inl hu, by rw [← Real.rpow_add hu, show n + (m + -n) = m by ring]⟩
  have hn : n = ((j - k : ℤ) : ℝ) := by push_cast; linarith
  refine ⟨Or.inr ⟨hu, j - k, hn⟩, ?_⟩
  rw [hk, hn, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← zpow_add₀ hu]
  congr 1
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #53: one division step by `(e + f x)^2`. -/
theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.body
      rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.result rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, hf, -, -⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hD.self_of_nhds
  have hE0 : e + f * t ≠ 0 := fun h => hE2 (by simp [h])
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d * (f ^ 2)⁻¹)).add
    (h2.const_mul ((b * e + -(a * f)) * (d * e + -(c * f)) * (f ^ 2)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hA0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  linear_combination (-U * V * (e + f * t)) * hrel

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_03Version4_16Rule069ThreeLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_03Version4_16Rule069ThreeLinearPowersSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_03Version4_16Rule069ThreeLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_03Version4_16Rule069ThreeLinearPowersSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion.conditions rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion.body rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion.result rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : f ^ (k1 - 1) = f ^ k1
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜) + -1 * 1) (r := f ^ k1 * f⁻¹) (k1 - 1) (H5)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x) := hz2
  have hp4 := L.shift (v := c + d * x) (e := (-n - (k1 : 𝕜)) + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x))) (-1) (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : f ^ (1 - k1) = (f ^ k1)⁻¹
      * f := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := -1 * (k1 : 𝕜) + 1) (r := (f ^ k1)⁻¹ * f) (1 - k1) (H5)
      (by push_cast; ring) (hz3)
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * (k1 : 𝕜) + 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)) (1 - k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H6, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨⟨H6, hp1.1⟩, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨hp5.1, hp6.1⟩, ⟨hp3.1, hp1.1⟩, mul_ne_zero ((zpow_ne_zero k1 H3)) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp3.1, (zpow_ne_zero k1 H3)⟩, hp2.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜)) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion_holds_real : rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion_holds_complex : rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion.HoldsForAllExponents .complex := rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion.conditions rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion.body rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion.result rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) - 1 := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (-k1 - 1) = (d ^ k1)⁻¹
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (-n - (k1 : 𝕜) - 1) + n) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hp4 := L.shift (v := a + b * x) (e := (-n - (k1 : 𝕜) - 1) + -1 * 1) (r := P.pow (a + b
      * x) (-n - (k1 : 𝕜) - 1) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹ := hz2
  have hp5 := L.shift (v := c + d * x) (e := -n - (k1 : 𝕜) - 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹)) (-1) (-k1 - 1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)⁻¹) (-k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp7 := L.pow_eq_of_zpow_eq (v := d) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨hp4.1, hp5.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, ⟨⟨hp4.1, hp1.1⟩, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, hp6.1, ⟨hp7.1, hp3.1⟩, hp1.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜) - 1) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion_holds_real : rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion_holds_complex : rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion.HoldsForAllExponents .complex := rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.1.3 #58, with c f - d e ≠ 0. -/
def rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200242
  description := "RUBI 1.1.1.3 #58"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:58" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#58"

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate.conditions rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate.body rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate.result rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H6)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H7, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))) (H9)⟩, ⟨H7, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H9⟩, ⟨⟨hp1.1, hp2.1, (zpow_ne_zero k1 H5)⟩, hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_01_01_03Version4_16Rule058TwoLinearPowersOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
