module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedPowerSubstitution
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.2: substitution of a power

Rules with `y = x^(m + 1)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "m" + 1 ≠ 0 ∧ ∀ v, P.powDefined v (env "m") → P.powDefined v (env "n") →
      P.powDefined (P.pow v (env "m" + 1)) (env "n" * (env "m" + 1)⁻¹) ∧
        P.pow (P.pow v (env "m" + 1)) (env "n" * (env "m" + 1)⁻¹) = P.pow v (env "n")) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  obtain ⟨M0, hs⟩ := hs env hc
  simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hF hs M0 ⊢
  refine ⟨1 * (m + 1)⁻¹, fun v => (m + 1) * P.pow v m, ?_⟩
  filter_upwards [hF] with v h
  obtain ⟨⟨hm, hn, h1⟩, -, h2⟩ := h
  obtain ⟨g1, g2⟩ := hs v hm hn
  have v0 := L.pow.ne_zero _ _ hm
  have hM : P.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; rfl)
  have hd := (L.pow.hasStrictDerivAt hM).congr_deriv (g' := (m + 1) * P.pow v m) (by rw [add_sub_cancel_right])
  rw [g2]
  refine ⟨⟨hM, hd, mul_ne_zero M0 (L.alg.ne_zero _ _ hm)⟩, ⟨M0, rfl⟩, ⟨⟨⟨M0, .inr g1⟩, h1⟩, ⟨M0, .inr g1⟩, h2⟩, ?_⟩
  field_simp

/-- Over ℝ: `(v^M)^(n/M) = v^n` for `v > 0`, and for every `v ≠ 0` if `n/M` is an integer. -/

theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_real : rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .real := by
  refine rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution] at hc
  read_rule at hc
  generalize env "m" = m, env "n" = n at hc ⊢
  obtain ⟨M0, h⟩ := hc
  have L := InterpretationLaws.real
  refine ⟨M0, fun v hm hn => ?_⟩
  have hM : PowerExtension.real.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; rfl)
  by_cases v0 : 0 < v
  · have h1 : 0 < v ^ (m + 1) := Real.rpow_pos_of_pos v0 _
    refine ⟨.inl h1, ?_⟩
    change (v ^ (m + 1)) ^ (n * (m + 1)⁻¹) = v ^ n
    rw [← Real.rpow_mul v0.le]; congr 1; field_simp
  · have i1 := (hm.resolve_left v0).2
    have i2 := (hn.resolve_left v0).2
    obtain ⟨-, k, hk⟩ := h.resolve_left (fun h => h.elim (fun h => h i2) (fun h => h i1))
    rw [hk]
    refine ⟨L.pow.int_defined _ _ (L.alg.ne_zero _ _ hM), ?_⟩
    rw [L.pow.pow_int, ← (L.alg.mul_int _ _ k hM).2, ← hk]; congr 1; field_simp

/-- Over ℂ: `(v^M)^(n/M) = v^n` for an integer `n/M`, and for a real `M` with `|M| ≤ 1`, where `M arg v` stays in `(-π, π)`. -/

theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws InterpretationLaws.complex fun env hc => ?_
  simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "m" = m, env "n" = n at hc ⊢
  obtain ⟨M0, h1, h2⟩ := hc
  have L := InterpretationLaws.complex
  refine ⟨M0, fun v hm hn => ?_⟩
  have hM : PowerExtension.complex.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; rfl)
  have v0 := L.pow.ne_zero _ _ hm
  have int : (∃ k : ℤ, n * (m + 1)⁻¹ = k) → PowerExtension.complex.powDefined (PowerExtension.complex.pow v (m + 1)) (n * (m + 1)⁻¹) ∧
      PowerExtension.complex.pow (PowerExtension.complex.pow v (m + 1)) (n * (m + 1)⁻¹) = PowerExtension.complex.pow v n := by
    rintro ⟨k, hk⟩
    rw [hk]
    refine ⟨L.pow.int_defined _ _ (L.alg.ne_zero _ _ hM), ?_⟩
    rw [L.pow.pow_int, ← (L.alg.mul_int _ _ k hM).2, ← hk]; congr 1; field_simp
  by_cases hi : ∃ k : ℤ, n * (m + 1)⁻¹ = k
  · exact int hi
  have h1 := h1.resolve_left fun h => hi h.2
  have h2 := h2.resolve_left fun h => hi h.2
  obtain ⟨r, hr, r1, r2⟩ : ∃ r : ℝ, m + 1 = r ∧ r ≤ 1 ∧ -1 ≤ r := by
    generalize m + 1 = M at h1 h2 ⊢
    rcases h1 with ⟨h3, -, h4⟩ | rfl
    · refine ⟨M.re, Complex.ext rfl h3, h4.le, ?_⟩
      rcases h2 with ⟨-, -, h5⟩ | rfl
      · exact (by simpa using h5.le)
      · simp
    · exact ⟨1, by simp, le_rfl, by norm_num⟩
  by_cases hv : v ∈ Complex.slitPlane
  · have a1 := Complex.neg_pi_lt_arg v
    have a2 := lt_of_le_of_ne (Complex.arg_le_pi v) (Complex.mem_slitPlane_iff_arg.1 hv).1
    have e : (Complex.log v * (m + 1)).im = Complex.arg v * r := by rw [hr, Complex.im_mul_ofReal, Complex.log_im]
    have b1 : -Real.pi < Complex.arg v * r := by nlinarith [abs_lt.2 ⟨a1, a2⟩, abs_le.2 ⟨r2, r1⟩, abs_mul (Complex.arg v) r, abs_nonneg r, abs_nonneg (Complex.arg v), neg_abs_le (Complex.arg v * r)]
    have b2 : Complex.arg v * r < Real.pi := by nlinarith [abs_lt.2 ⟨a1, a2⟩, abs_le.2 ⟨r2, r1⟩, abs_mul (Complex.arg v) r, abs_nonneg r, abs_nonneg (Complex.arg v), le_abs_self (Complex.arg v * r)]
    refine ⟨.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, L.alg.ne_zero _ _ hM⟩), ?_⟩
    · change Complex.arg (v ^ (m + 1)) ≠ _
      rw [Complex.cpow_def_of_ne_zero v0, Complex.arg_exp, toIocMod_eq_self Real.two_pi_pos |>.2 (by rw [e]; constructor <;> linarith), e]
      exact b2.ne
    · change (v ^ (m + 1)) ^ (n * (m + 1)⁻¹) = v ^ n
      rw [← Complex.cpow_mul _ (by rw [e]; exact b1) (by rw [e]; exact b2.le)]
      congr 1; field_simp
  · obtain ⟨-, i, hi1⟩ := hm.resolve_left hv
    obtain ⟨-, j, hj⟩ := hn.resolve_left hv
    refine absurd ?_ hi
    have e : r = ((i + 1 : ℤ) : ℝ) := by
      have : ((i + 1 : ℤ) : ℂ) = (r : ℂ) := by rw [← hr, hi1]; push_cast; rfl
      exact_mod_cast this.symm
    have c1 : i + 1 ≤ 1 := by rw [e] at r1; exact_mod_cast r1
    have c2 : -1 ≤ i + 1 := by rw [e] at r2; exact_mod_cast r2
    have c3 : i + 1 ≠ 0 := fun h => M0 (by rw [hi1]; exact_mod_cast h)
    rcases (by omega : i + 1 = 1 ∨ i + 1 = -1) with h | h
    · exact ⟨j, by rw [hj, hi1, show (i : ℂ) + 1 = 1 by exact_mod_cast h]; simp⟩
    · exact ⟨-j, by rw [hj, hi1, show (i : ℂ) + 1 = -1 by exact_mod_cast h]; push_cast; ring⟩

end OSR.Rubi
