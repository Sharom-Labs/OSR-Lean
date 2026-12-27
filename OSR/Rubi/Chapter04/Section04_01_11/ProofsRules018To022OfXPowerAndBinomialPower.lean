module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Sine

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.conditions rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.result rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkp] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkm] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "m" + env "n" * env "p") = some (m + n * p) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkm, hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkn, hkp, hkm] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined]
  · simp only [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, eval, hnp, hmn, hkn, hkp, hkm]
    rw [zpow_add₀ ht0, mul_assoc (t ^ m), Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_real_integer_exponents : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.Holds .real := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_complex_integer_exponents : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.Holds .complex := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.conditions rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.result rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkp] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkm] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "m" + env "n" * env "p") = some (m + n * p) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkm, hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkn, hkp, hkm] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined]
  · simp only [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, eval, hnp, hmn, hkn, hkp, hkm]
    rw [zpow_add₀ ht0, mul_assoc (t ^ m), Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_real_integer_exponents : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.Holds .real := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_complex_integer_exponents : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.Holds .complex := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #18: rewriting as another integral. -/
theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.conditions
      rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.result
      rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #21: rewriting as the same integral. -/
theorem rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.conditions
      rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.body rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.result
      rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_real : rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_complex : rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #22: rewriting as the same integral. -/
theorem rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.conditions
      rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.body rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.result
      rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_real : rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_complex : rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
