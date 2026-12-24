module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem cothWeightedLogParts_parameters (env : String → ℝ) (gs : ∀ g∈rule155.conditions,g.Holds .real env) :
    ∃ j : ℤ, j<0 ∧ env "m"=2*(j:ℝ) := by
  have gi := gs _ (show rule155.conditions[0]! ∈ rule155.conditions by simp [rule155])
  have gl := gs _ (show rule155.conditions[1]! ∈ rule155.conditions by simp [rule155])
  norm_num [rule155,Defined,eval,Interp.real,Cond.Holds] at gi gl
  obtain ⟨j,h⟩ := gi
  have e := (intValue?_eq _ _).1 h
  exact ⟨j,by exact_mod_cast (show (j:ℝ)<0 by rwa [← e]),by linarith⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r164 with non-degeneracy conditions (numerically checked) -/
def rule160_listRule164Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r164_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 10003
  description := "RUBI 7.3.1 #164"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#164"

/-- integration.rubi_7_3_4_r144 with non-degeneracy conditions (numerically checked) -/
def rule160_listRule144_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r144_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 10111
  description := "RUBI 7.3.4 #144"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#144"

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

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule160_listRule164Section7_3_1_nondegenerate_real : rule160_listRule164Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule160_listRule164Section7_3_1_nondegenerate.conditions rule160_listRule164Section7_3_1_nondegenerate.body
    rule160_listRule164Section7_3_1_nondegenerate.result rule160_listRule164Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "f" + env "g" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g"))
      (.int 0)) (by simp [rule160_listRule164Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hg : env "g" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rule160_listRule164Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg' : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by
    intro h; apply hg; rw [hg', h]; ring
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule160_listRule164Section7_3_1_nondegenerate.body →
      0 < env "f" + env "g" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule160_listRule164Section7_3_1_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule160_listRule164Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      have hq := S7_3.one_sub_sq_mul_ne hB.2.1 hB.2.2
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.2.1, hB.2.2, sub_eq_add_neg] at hq ⊢
      exact hq
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rule160_listRule164Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hg, hcz, hB.1,
      hB.2.1, hB.2.2]
  · simp only [rule160_listRule164Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * t)) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real
        (recEnv env (rule160_listRule164Section7_3_1_nondegenerate.integrals.map (·.1)) Φ "x" w) rule160_listRule164Section7_3_1_nondegenerate.result) =
        fun w => (env "f" + env "g" * w ^ 2) *
              (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ 2 * (2 * env "g")⁻¹ +
            -(env "e" * 2⁻¹) * (w ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ 2) +
            env "b" * (env "c")⁻¹ * Φ "I1" w + env "b" * env "c" * env "e" * Φ "I2" w := by
      funext w
      simp [rule160_listRule164Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule160_listRule164Section7_3_1_nondegenerate.body =
        t * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      simp [rule160_listRule164Section7_3_1_nondegenerate, eval, Interp.real, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hQ := Toolkit.hasDerivAt_real_even_quadratic_alt (env "f") (env "g") t
    have hLn := (hQ.log hL0.ne').const_mul (env "e") |>.const_add (env "d")
    have hA2 := hA.pow 2
    have hX2 := hasDerivAt_pow 2 t
    refine (((((hQ.mul hLn).mul hA2).mul_const _).add
      ((hX2.mul hA2).const_mul _)).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    have hD' := S7_3.one_sub_sq_mul_ne h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    have hL' : env "f" + env "g" * t ^ 2 ≠ 0 := hL0.ne'
    have hf : env "f" ≠ 0 := by
      intro h; apply hg; rw [hg', h]; ring
    have hfac : env "f" + env "g" * t ^ 2 = env "f" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [hg']; ring
    generalize Real.log (env "f" + env "g" * t ^ 2) = L
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = A
    rw [hfac] at hL' ⊢
    rw [hg']
    field_simp
    ring

theorem rule160_listRule144_nondegenerate_real : rule160_listRule144_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule160_listRule144_nondegenerate.conditions rule160_listRule144_nondegenerate.body
    rule160_listRule144_nondegenerate.result rule160_listRule144_nondegenerate.integrals
  exact rule160_listRule164Section7_3_1_nondegenerate_real

end

end OSR.Rubi.S7_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_real : OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "g")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1, OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule160_listRule144_real : OSR.Rubi.S7_3_4.rule160_listRule144.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "g")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule160_listRule144, OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule160_listRule144])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule160_listRule144])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule160_listRule164Section7_3_1_nondegenerate_real
