module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_10.StatedVersion4_16Rule003
public import OSR.Toolkit.HypergeometricIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 8.10: proofs (core v2 layout, docs/core-v2.md)

The rule in any interpretation with the power laws (`PowerDerivativeLaws`) and `HypergeometricPFQ`
(`PFQCalc`), away from the point where the argument of `J` is `0`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The orders that are not `-1, -2, …`. -/
def Section08_10.IsNotNegativeIntegerOrder {𝕜 : Type} [Field 𝕜] (n : 𝕜) : Prop := ∀ m : ℕ, n + 1 ≠ -m

/-- `J` for such an order `n`: where `uⁿ` is defined it is `(u/2)ⁿ/Γ(n + 1) ₀F₁(; n + 1; -u²/4)`;
`g` is the gamma function. -/
structure Section08_10.BesselSeries {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) (J : 𝕜 → 𝕜 → 𝕜) (g : 𝕜 → 𝕜) : Prop where
  eq : ∀ n : 𝕜, IsNotNegativeIntegerOrder n → ∀ u, P.powDefined u n → J n u =
    P.pow u n * (P.pow 2 n)⁻¹ * (g (n + 1))⁻¹ * F 0 {n + 1} (-(4⁻¹ * u ^ 2))
  two : ∀ a, P.powDefined 2 a ∧ P.pow 2 a ≠ 0
  gamma : ∀ n : 𝕜, IsNotNegativeIntegerOrder n → g (n + 1) ≠ 0 ∧ g (n + 2) = (n + 1) * g (n + 1)
  order : ∀ n : 𝕜, (∀ k : ℤ, n ≠ k) ∨ (I.lt 0 n ∨ n = 0) → IsNotNegativeIntegerOrder n

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {J : 𝕜 → 𝕜 → 𝕜} {g : 𝕜 → 𝕜}

theorem rubi08_10Version4_16Rule003BesselJClosedForm_excluded_points_isolated (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (hJ : ∀ n z, I.ext.head ⟨"rubi1", "BesselJ"⟩ [n, z] = J n z)
    (hJ' : ∀ n z : 𝕜, I.ext.headDefined ⟨"rubi1", "BesselJ"⟩ [n, z] → z ≠ 0 → P.powDefined z n)
    (bs : Section08_10.BesselSeries I P F J g) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi08_10Version4_16Rule003BesselJClosedForm.conditions rubi08_10Version4_16Rule003BesselJClosedForm.body rubi08_10Version4_16Rule003BesselJClosedForm.excluded ∧
    AntiderivativeHoldsForAllExponents I P "x" rubi08_10Version4_16Rule003BesselJClosedForm.conditions (undefinedAtZerosOf rubi08_10Version4_16Rule003BesselJClosedForm.body rubi08_10Version4_16Rule003BesselJClosedForm.excluded)
      rubi08_10Version4_16Rule003BesselJClosedForm.result := by
  refine ⟨fun env hcs t _ e he => ?_, ?_⟩
  · simp [rubi08_10Version4_16Rule003BesselJClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    obtain ⟨hb, -⟩ := hcs
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    by_cases h : env "a" + env "b" * t = 0
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simp only [Function.update_self, Function.update_of_ne (show "a" ≠ "x" by decide),
        Function.update_of_ne (show "b" ≠ "x" by decide)]
      exact fun h' => hv (mul_left_cancel₀ hb (by linear_combination h' - h))
    · refine nhdsWithin_le_nhds ?_
      simp only [Function.update_self, Function.update_of_ne (show "a" ≠ "x" by decide),
        Function.update_of_ne (show "b" ≠ "x" by decide)]
      exact ContinuousAt.eventually_ne (by fun_prop) h
  intro env hcs t hF
  simp [rubi08_10Version4_16Rule003BesselJClosedForm, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hJ, hg, hg', hc.head1,
    hc.dom1, K.pow_neg_one, K.pow_two, two_ne_zero_of_trigAndExpLaws, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hb, hn⟩ := hcs
  have hn1 := bs.order n (by tauto)
  replace hF : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * v) n := by
    filter_upwards [hF.1, hF.2] with v h1 h2 using hJ' _ _ h1 h2
  have hn2 : ∀ m : ℕ, n + 2 ≠ -m := fun m h => hn1 (m + 1) (by push_cast; linear_combination h)
  have hs : ∀ m : ℕ, (n + 1) * 2⁻¹ ≠ -m := fun m h => hn1 (2 * m) (by
    push_cast; linear_combination 2 * h)
  have es : (n + 1) * 2⁻¹ + 1 = (n + 3) * 2⁻¹ := by ring
  have hs' := add_one_ne_neg_natCast hs
  rw [es] at hs'
  obtain ⟨hg1, hg2⟩ := bs.gamma n hn1
  have hn0 : n + 1 ≠ 0 := by simpa using hn1 0
  have hg3 : g (n + 2) ≠ 0 := by rw [hg2]; exact mul_ne_zero hn0 hg1
  refine ⟨⟨⟨hF.mono fun v hv => K.defined_add_one hv, hs', hn1⟩, ⟨(bs.two n).1, hn2⟩,
    .inl ⟨⟨(bs.two n).2, hb⟩, hg3⟩⟩, ?_⟩
  have hu := hF.self_of_nhds
  have hu0 := K.ne_zero _ _ hu
  obtain ⟨d, h1, h2⟩ := hc.step (a := 0) (b := {n + 1}) (by simp) hs
    (-(4⁻¹ * (a + b * t) ^ 2))
  rw [es] at h1 h2
  have hl : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have H := ((K.hasDerivAt_comp (f := fun v => a + b * v) (K.defined_add_one hu) hl).fun_mul
    (h1.comp t ((hl.fun_pow 2).const_mul 4⁻¹).fun_neg)).mul_const
      ((g (n + 2))⁻¹ * (b⁻¹ * (P.pow 2 n)⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have p1 : P.pow (a + b * t) (n + 1) = P.pow (a + b * t) n * (a + b * t) := by
      simpa using K.pow_add_int (a + b * t) n 1 hu0
    rw [bs.eq n hn1 _ hu, add_sub_cancel_right, p1, hg2]
    have h3 := (bs.two n).2
    simp only [Function.comp]
    generalize F ((n + 1) * 2⁻¹ ::ₘ 0) ((n + 3) * 2⁻¹ ::ₘ {n + 1}) (-(4⁻¹ * (a + b * t) ^ 2)) = A
      at h2 ⊢
    generalize F 0 {n + 1} (-(4⁻¹ * (a + b * t) ^ 2)) = B at h2 ⊢
    generalize P.pow 2 n = p at *
    generalize P.pow (a + b * t) n = q at *
    generalize a + b * t = u at *
    have e : (n + 1) * q * b * A + q * u * (d * -(4⁻¹ * (((2 : ℕ) : 𝕜) * u ^ (2 - 1) * b))) =
        q * b * (n + 1) * B := by
      push_cast
      linear_combination 2 * q * b * h2
    rw [e]
    field_simp
  · simp only [Function.comp, Multiset.insert_eq_cons, Multiset.cons_zero]

theorem Section08_10.pfq_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi08_10Version4_16Rule003BesselJClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_10Version4_16Rule003BesselJClosedForm.heads, Heads.gamma, Heads.besselJ, Heads.hypergeometricPFQ]

theorem Section08_10.pfq_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex rubi08_10Version4_16Rule003BesselJClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_10Version4_16Rule003BesselJClosedForm.heads, Heads.gamma, Heads.besselJ, Heads.hypergeometricPFQ]

theorem Section08_10.gamma_add_one_ne_zero_and_gamma_add_two {n : ℂ} (h : IsNotNegativeIntegerOrder n) :
    Complex.Gamma (n + 1) ≠ 0 ∧ Complex.Gamma (n + 2) = (n + 1) * Complex.Gamma (n + 1) := by
  refine ⟨Complex.Gamma_ne_zero h, ?_⟩
  rw [← Complex.Gamma_add_one _ (by simpa using h 0)]
  congr 1
  ring

theorem Section08_10.div_two_cpow {n u : ℂ} (hu : u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ k : ℤ, n = k) :
    (u / 2) ^ n = u ^ n * ((2 : ℂ) ^ n)⁻¹ := by
  rcases hu with hu | ⟨-, k, rfl⟩
  · have h0 := Complex.slitPlane_ne_zero hu
    have h2 := Complex.log_ofReal_mul (r := 2⁻¹) (by norm_num) h0
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero h0 two_ne_zero), Complex.cpow_def_of_ne_zero h0,
      Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.exp_neg, ← Complex.exp_add]
    have h3 : u / 2 = ((2⁻¹ : ℝ) : ℂ) * u := by push_cast; ring
    have h4 : Complex.log 2 = (Real.log 2 : ℝ) := by
      rw [Complex.ofReal_log zero_le_two]; norm_num
    rw [h3, h2, h4, Real.log_inv]
    push_cast
    ring_nf
  · simp only [Complex.cpow_intCast, div_zpow]
    rfl

theorem Section08_10.besselJ_eq {n u : ℂ} (hn : IsNotNegativeIntegerOrder n)
    (hu : u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ k : ℤ, n = k) :
    Complex.besselJ n u = u ^ n * ((2 : ℂ) ^ n)⁻¹ * (Complex.Gamma (n + 1))⁻¹ *
      hypergeometricPFQ 0 {n + 1} (-(4⁻¹ * u ^ 2)) := by
  rw [Complex.besselJ, div_two_cpow hu, show -(u / 2) ^ 2 = -(4⁻¹ * u ^ 2) by ring]
  simp only [hypergeometricPFQ, Multiset.map_singleton, Multiset.prod_singleton]
  field_simp [(gamma_add_one_ne_zero_and_gamma_add_two hn).1]

theorem Section08_10.isNotNegativeIntegerOrder_of_not_int_or_nonneg {x : ℝ} (h : (∀ k : ℤ, x ≠ k) ∨ 0 ≤ x) : IsNotNegativeIntegerOrder x := fun m e =>
  h.elim (fun h => h (-m - 1) (by push_cast; linarith))
    (fun h => by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)

theorem Section08_10.isNotNegativeIntegerOrder_ofReal_iff {x : ℝ} : IsNotNegativeIntegerOrder (x : ℂ) ↔ IsNotNegativeIntegerOrder x :=
  forall_congr' fun m => not_congr (by exact_mod_cast Iff.rfl)

theorem Section08_10.BesselSeries.complex (E : HeadInterpretation ℂ) : BesselSeries (FieldInterpretation.complex.withHeadInterpretation E) (.complexWithHeads E)
    hypergeometricPFQ Complex.besselJ Complex.Gamma where
  eq _ hn _ hu := besselJ_eq hn hu
  two a := ⟨.inl (.inl (by simp)), by
    change (2 : ℂ) ^ a ≠ 0
    simp [Complex.cpow_eq_zero_iff]⟩
  gamma _ hn := gamma_add_one_ne_zero_and_gamma_add_two hn
  order n h := by
    rcases h with h | ⟨h1, h2, h3⟩ | rfl
    · exact fun m e => h (-m - 1) (by push_cast; linear_combination e)
    · have e : n = (n.re : ℂ) := Complex.ext rfl (by simpa using h2)
      rw [e, isNotNegativeIntegerOrder_ofReal_iff]
      exact isNotNegativeIntegerOrder_of_not_int_or_nonneg (.inr (le_of_lt (by simpa using h3)))
    · exact_mod_cast isNotNegativeIntegerOrder_ofReal_iff.2 (isNotNegativeIntegerOrder_of_not_int_or_nonneg (x := 0) (.inr le_rfl))

theorem Section08_10.BesselSeries.real (E : HeadInterpretation ℝ) : BesselSeries (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E)
    realHypergeometricPFQ realBesselJ Real.Gamma where
  eq n hn u hu := by
    have hu' : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, n = k := hu
    have h := besselJ_eq (n := n) (u := u) (isNotNegativeIntegerOrder_ofReal_iff.2 hn) (hu'.imp
      (fun h => .inl (by simpa using h)) fun ⟨h, k, hk⟩ => ⟨by exact_mod_cast h, k, by rw [hk]; simp⟩)
    have h1 := hypergeometricPFQ_ofReal (a := 0) (b := {n + 1}) (by simp) (-(4⁻¹ * u ^ 2))
    have h2 : (2 : ℂ) ^ (n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow zero_le_two]; norm_num
    have h3 : (u : ℂ) ^ (n : ℂ) = ((u ^ n : ℝ) : ℂ) := by
      rcases hu' with hu' | ⟨-, k, rfl⟩
      · rw [Complex.ofReal_cpow hu'.le]
      · rw [Complex.ofReal_intCast, Complex.cpow_intCast, Real.rpow_intCast, Complex.ofReal_zpow]
    simp only [Multiset.map_zero, Multiset.map_singleton] at h1
    push_cast at h1
    rw [besselJ_ofReal (hu'.imp id And.right), h1, h2, h3, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.Gamma_ofReal] at h
    exact_mod_cast h
  two a := ⟨.inl two_pos, (Real.rpow_pos_of_pos two_pos a).ne'⟩
  gamma n hn := by
    have h := gamma_add_one_ne_zero_and_gamma_add_two (isNotNegativeIntegerOrder_ofReal_iff.2 hn)
    have e : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    have e2 : ((n : ℂ) + 2) = ((n + 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, e2, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
    exact_mod_cast h
  order n h := isNotNegativeIntegerOrder_of_not_int_or_nonneg (h.imp id fun h => h.elim le_of_lt fun h => h.ge)

theorem rubi08_10Version4_16Rule003BesselJClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_10Version4_16Rule003BesselJClosedForm.heads rubi08_10Version4_16Rule003BesselJClosedForm .real := by
  refine ⟨Section08_10.pfq_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have hg := hE Heads.gamma (.head _) _ rfl
  have hJ := hE Heads.besselJ (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.gamma, Heads.besselJ] at hg hJ
  exact rubi08_10Version4_16Rule003BesselJClosedForm_excluded_points_isolated (PowerDerivativeLaws.realWithHeads E)
    (.real (.tail _ (.tail _ (.head _))) hE) (fun a => (hg [a]).1) (fun a => (hg [a]).2)
    (fun n z => (hJ [n, z]).1)
    (fun n z h h0 => ((hJ [n, z]).2.1 h).imp id fun h => ⟨h0, h⟩) (.real E)

theorem rubi08_10Version4_16Rule003BesselJClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_10Version4_16Rule003BesselJClosedForm.heads rubi08_10Version4_16Rule003BesselJClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_10.pfq_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  have hg := hE Heads.gamma (.head _) _ rfl
  have hJ := hE Heads.besselJ (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.gamma, Heads.besselJ] at hg hJ
  exact rubi08_10Version4_16Rule003BesselJClosedForm_excluded_points_isolated (PowerDerivativeLaws.complexWithHeads E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (fun a => (hg [a]).1) (fun a => (hg [a]).2)
    (fun n z => (hJ [n, z]).1)
    (fun n z h h0 => ((hJ [n, z]).2.1 h).imp id fun h => ⟨h0, h⟩) (.complex E)

end

end OSR.Rubi
