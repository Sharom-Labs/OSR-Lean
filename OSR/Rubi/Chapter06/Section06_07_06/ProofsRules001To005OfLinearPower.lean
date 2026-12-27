module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9814
  description := "RUBI 6.7.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:1" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#1"

/-- integration.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9819
  description := "RUBI 6.7.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:2" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#2"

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

theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion_holds_real_integer_exponents : rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.conditions rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.body rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.result rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h
    simp [FieldInterpretation.real] at h
    exact_mod_cast h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sech, RealFunctions.csch, hch] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
    have hC0 : Real.cosh (env "a" + env "b" * t) ≠ 0 := hch _
    have hS0 : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
    have hB : Real.cosh (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto
    rw [show RealFunctions.coth (env "a" + env "b" * t) ^ kp = RealFunctions.coth (env "a" + env "b" * t) ^ (kp - 2) * RealFunctions.coth (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize RealFunctions.coth (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh] at ⊢
    try generalize Real.cosh (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sinh (env "a" + env "b" * t) = S at *
    generalize Real.cosh (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*P*Q) * hrel

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative behind 6.7.6 #1 and #2: `S` is `sinh` or `cosh` of `a + b x`, and `C` is the
other one, at the point `t`. -/
theorem Section06_07_06.hasDerivAt_linear_zpow_mul_hyperbolic_zpow_parts {S : 𝕜 → 𝕜} {C b c d t : 𝕜} {Φ : 𝕜 → 𝕜} {m n : ℤ}
    (hS : HasDerivAt S (C * b) t) (hm : 0 < m) (hb : b ≠ 0) (hn : (n : 𝕜) + 1 ≠ 0)
    (h0 : S t ≠ 0 ∨ 0 ≤ n)
    (hΦ : HasDerivAt Φ ((c + d * t) ^ (m + -1) * S t ^ (n + 1)) t) :
    HasDerivAt (fun x => (c + d * x) ^ m * S x ^ (n + 1) * ((n + 1 : 𝕜)⁻¹ * b⁻¹) +
      -(d * m * ((n + 1 : 𝕜)⁻¹ * b⁻¹) * Φ x)) ((c + d * t) ^ m * S t ^ n * C) t := by
  have hl : HasDerivAt (fun x => c + d * x) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have h1 := (hasDerivAt_zpow m (c + d * t) (.inr hm.le)).comp t hl
  have h2 := (hasDerivAt_zpow (n + 1) (S t) (h0.imp_right (by omega))).comp t hS
  refine (((h1.mul h2).mul_const ((n + 1 : 𝕜)⁻¹ * b⁻¹)).add (hΦ.const_mul _).neg).congr_deriv ?_
  simp only [Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one,
    ← sub_eq_add_neg]
  field_simp
  ring

/-- 6.7.6 #1 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (K : DerivativeLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.conditions rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.body
      rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.result rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn, Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, hb, hn1⟩ := hcs
  have hm0 : 0 < m := by exact_mod_cast (hlt 0 m).1 (by simpa [em] using hm0)
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hF
  have h3' : n + 1 < 0 → ∀ᶠ x in 𝓝 t, ¬I.fn UnaryOperation.sinh (env "a" + env "b" * x) = 0 :=
    fun h => h3 (by omega)
  have hu : HasDerivAt (fun x => env "a" + env "b" * x) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  refine ⟨⟨fun h => absurd h (by omega), h2, h3'⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h0 : I.fn UnaryOperation.sinh (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact .inl (h3 h).self_of_nhds
    · exact .inr (by omega)
  rw [en] at hn1 ⊢
  rw [em]
  exact Section06_07_06.hasDerivAt_linear_zpow_mul_hyperbolic_zpow_parts ((K.sinh _).hasDerivAt.comp t hu) hm0 hb hn1 h0 hΦ

/-- 6.7.6 #2 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (K : DerivativeLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.conditions rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.body
      rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.result rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn, Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, hb, hn1⟩ := hcs
  have hm0 : 0 < m := by exact_mod_cast (hlt 0 m).1 (by simpa [em] using hm0)
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have h3' : n + 1 < 0 → ∀ᶠ x in 𝓝 t, ¬I.fn UnaryOperation.cosh (env "a" + env "b" * x) = 0 :=
    fun h => h3 (by omega)
  have hu : HasDerivAt (fun x => env "a" + env "b" * x) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  refine ⟨⟨fun h => absurd h (by omega), h2, h3'⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h0 : I.fn UnaryOperation.cosh (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact .inl (h3 h).self_of_nhds
    · exact .inr (by omega)
  rw [en] at hn1 ⊢
  rw [em]
  exact (Section06_07_06.hasDerivAt_linear_zpow_mul_hyperbolic_zpow_parts ((K.cosh _).hasDerivAt.comp t hu) hm0 hb hn1 h0 hΦ).congr_deriv
    (mul_right_comm _ _ _)

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.Holds .real :=
  rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.Holds .complex :=
  rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.Holds .real :=
  rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.Holds .complex :=
  rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.6 #5: splitting into two integrals. -/
theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.conditions
      rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.body rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.result
      rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.coth (a + b * t)) p /
    (I.fn UnaryOperation.coth (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (a + b * t)) n /
    (I.fn UnaryOperation.cosh (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq] at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + (-2)) = W3 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t)) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion_holds_real : rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion_holds_complex : rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule005LinearPowerTimesCoshPowerTimesCothPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #1: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.conditions
      rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.body rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.result
      rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.sinh (a + b * t)) n *
    (I.fn UnaryOperation.sinh (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t)) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_real : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_off_all_cuts : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_complex : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 6.7.6 #2: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.conditions
      rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.body rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.result
      rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (a + b * t)) n *
    (I.fn UnaryOperation.cosh (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t)) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_real : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_complex : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy_holds_complex_integer_exponents : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy, rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy_holds_complex : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy, rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy_holds_real : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy, rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy_holds_real_integer_exponents : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy, rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy_holds_complex_integer_exponents : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy, rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy_holds_complex : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy, rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy_holds_real : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy, rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy_holds_real_integer_exponents : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy, rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion.conditions rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion.body rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion.result rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3⟩ := hc
  simp only [L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hx1 : I.fn .cosh (a + b * x) ≠ 0 := (L.fn.tanh_ne _ H7)
  have hz1 : I.fn .cosh (a + b * x) ^ (-k2) = (I.fn .cosh (a + b
      * x) ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.fn.tanh_ne _ H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x) * (I.fn .cosh (a + b
      * x))⁻¹) (e := (k2 : 𝕜)) (r := I.fn .sinh (a + b * x) ^ k2 * (I.fn .cosh (a + b
      * x) ^ k2)⁻¹) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show I.fn .sinh (a + b * x) * (I.fn .cosh (a + b * x))⁻¹ = I.fn .sinh (a + b * x)
          * I.fn .cosh (a + b * x) ^ (-1 : ℤ) by (generalize I.fn .sinh (a + b * x) = X2 at *; generalize I.fn .cosh (a + b * x) = X1 at *; field_simp), mul_zpow, ← zpow_mul (I.fn .cosh (a + b * x)), show (-1 : ℤ) * k2 = -k2 by ring, hz1])
  have hz2 : I.fn .sinh (a + b * x) ^ (k2 - 2) = I.fn .sinh (a + b * x) ^ k2 * (I.fn .sinh (a + b
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H6) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : I.fn .cosh (a + b * x) ^ (2 - k2) = (I.fn .cosh (a + b * x) ^ k2)⁻¹
      * I.fn .cosh (a + b * x) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.fn.tanh_ne _ H7) (-1) 2 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x) * (I.fn .cosh (a + b
      * x))⁻¹) (e := (k2 : 𝕜) + -1 * 2) (r := I.fn .sinh (a + b * x) ^ k2 * (I.fn .sinh (a + b
      * x) ^ 2)⁻¹ * ((I.fn .cosh (a + b * x) ^ k2)⁻¹ * I.fn .cosh (a + b
      * x) ^ 2)) (k2 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show I.fn .sinh (a + b * x) * (I.fn .cosh (a + b * x))⁻¹ = I.fn .sinh (a + b * x)
          * I.fn .cosh (a + b * x) ^ (-1 : ℤ) by (generalize I.fn .sinh (a + b * x) = X2 at *; generalize I.fn .cosh (a + b * x) = X1 at *; field_simp), mul_zpow, ← zpow_mul (I.fn .cosh (a + b * x)), show (-1 : ℤ) * (k2 - 2) = 2 - k2 by ring, hz2, hz3])
  have hz4 : I.fn .sinh (a + b * x) ^ (k1 - 2) = I.fn .sinh (a + b * x) ^ k1 * (I.fn .sinh (a + b
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜) + -1
      * 2) (r := I.fn .sinh (a + b * x) ^ k1 * (I.fn .sinh (a + b
      * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _, hp1.1⟩, H7, hp3.1⟩, ⟨H4, L.sinh_defined _, hp4.1⟩, H7, hp2.1⟩,
      ?_⟩
  have hx2 : I.fn .cosh (a + b * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.tanh_ne _ H7))
  have hx3 : I.fn .sinh (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hw0 := L.fn.hsq (a + b * x)
  generalize I.fn .cosh (a + b * x) ^ k2 = Y1 at *
  generalize I.fn .sinh (a + b * x) ^ k1 = Y2 at *
  generalize I.fn .sinh (a + b * x) ^ k2 = Y3 at *
  generalize I.fn .cosh (a + b * x) = Y4 at *
  generalize I.fn .sinh (a + b * x) = Y5 at *
  linear_combination (norm := (field_simp; ring))
      (P.pow (c + d * x) m * Y2 * Y3 / (Y1 * Y5 ^ 2)) * hw0

theorem rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion_holds_real : rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion.HoldsForAllExponents .real := rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion_holds_complex : rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_06Rule004LinearPowerTimesSinhPowerTimesTanhPowerExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
