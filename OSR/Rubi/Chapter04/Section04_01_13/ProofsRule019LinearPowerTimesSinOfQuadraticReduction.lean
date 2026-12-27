module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9117
  description := "rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:19" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#19"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.13 #19**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩
  · simp only [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k - 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result) =
        fun w => (-1 * env "e") * (env "d" + env "e" * w) ^ (k - 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u * Φ "I1" w + env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I2" w := by
      funext w
      simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hCd).mul_const u |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "d" + env "e" * t)) * hu

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.13 #19: splitting into two integrals. -/
theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.conditions
      rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.body rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.result
      rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_complex : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy, rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule019LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents
