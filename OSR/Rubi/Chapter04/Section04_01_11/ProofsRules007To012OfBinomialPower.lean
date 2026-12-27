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

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule007BinomialPowerTimesSinRewriting.conditions rubi04_01_11Rule007BinomialPowerTimesSinRewriting.body rubi04_01_11Rule007BinomialPowerTimesSinRewriting.result rubi04_01_11Rule007BinomialPowerTimesSinRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule007BinomialPowerTimesSinRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined, eval, hkn, hkp] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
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
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined]
  · simp only [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule007BinomialPowerTimesSinRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule007BinomialPowerTimesSinRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, eval, hnp, hmn, hkn, hkp]
    rw [Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_real_integer_exponents : rubi04_01_11Rule007BinomialPowerTimesSinRewriting.Holds .real := rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_complex_integer_exponents : rubi04_01_11Rule007BinomialPowerTimesSinRewriting.Holds .complex := rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule008BinomialPowerTimesCosRewriting.conditions rubi04_01_11Rule008BinomialPowerTimesCosRewriting.body rubi04_01_11Rule008BinomialPowerTimesCosRewriting.result rubi04_01_11Rule008BinomialPowerTimesCosRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule008BinomialPowerTimesCosRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined, eval, hkn, hkp] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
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
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined]
  · simp only [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule008BinomialPowerTimesCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule008BinomialPowerTimesCosRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, eval, hnp, hmn, hkn, hkp]
    rw [Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_real_integer_exponents : rubi04_01_11Rule008BinomialPowerTimesCosRewriting.Holds .real := rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_complex_integer_exponents : rubi04_01_11Rule008BinomialPowerTimesCosRewriting.Holds .complex := rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #9: rewriting as the same integral. -/
theorem rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.conditions
      rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.body rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.result
      rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_real : rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_complex : rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #10: rewriting as the same integral. -/
theorem rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.conditions
      rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.body rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.result
      rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_real : rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_complex : rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #11: rewriting as another integral. -/
theorem rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.conditions
      rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.result
      rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #12: rewriting as another integral. -/
theorem rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.conditions
      rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.result
      rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi
