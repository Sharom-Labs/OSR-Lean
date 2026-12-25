module

public import OSR.Rubi.C1.S1_1_3_1.Stated5
public import OSR.Rubi.C1.S1_1_3_1.StatedMonomialRoot
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MonomialTower
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.1: substitution of a root of a monomial

Rules with `y = (c x^q)^(1/q)`.
-/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule53_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → env "q" ≠ 0 ∧ (∀ v, P.powDefined v (env "q") → P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c" * P.pow v (env "q")) (env "q")⁻¹) ∧
      (∃ k : ℤ, env "n" * env "q" = k)) :
    AntiderivSubstHoldsF I P "x" cs rule53.body rule53.result rule53.integrals rule53.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [rule53] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨q0, hn, ⟨k, hk⟩⟩ := hs
  simp only [one_mul]
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id _) h
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → P.powDefined (c * P.pow v q) q⁻¹ ∧ c * P.pow v q ≠ 0 ∧
      HasStrictDerivAt (fun w => P.pow (c * P.pow w q) q⁻¹) (P.pow (c * P.pow v q) q⁻¹ * v⁻¹) v ∧
      P.powDefined (P.pow (c * P.pow v q) q⁻¹) (n * q) ∧ P.pow (P.pow (c * P.pow v q) q⁻¹) (n * q) = P.pow (c * P.pow v q) n := by
    intro v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    have h3 : P.powDefined (c * P.pow v q) q⁻¹ := hn v h1 h2
    refine ⟨h3, u0, (strict_pow L.pow ((hx h1).const_mul c) h3).congr_deriv ?_, ?_, ?_⟩
    · have c0 := left_ne_zero_of_mul u0
      have V0 := right_ne_zero_of_mul u0
      generalize P.pow (c * P.pow v q) q⁻¹ = Y
      generalize P.pow v q = V at V0 ⊢
      field_simp
    · rw [hk]; exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h3)
    · rw [hk, L.pow.pow_int, ← (L.alg.mul_int _ _ k h3).2, ← hk]; congr 1; field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (c * P.pow w q) q⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨h3, u0, hd, _⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    have Y0 := L.alg.ne_zero _ _ h3
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (c * P.pow t q) q⁻¹)⁻¹, fun v => P.pow (c * P.pow v q) q⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_deriv hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨h3, u0, hd, e1, e2⟩ := hY v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ h3
  rw [← hC, e2]
  refine ⟨⟨⟨h1, q0, .inr h3⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨h1, q0, .inr h3⟩, Y0⟩, rfl⟩, ⟨.inr e1, h4⟩, ?_⟩
  generalize P.pow (c * P.pow v q) q⁻¹ = Y at Y0 ⊢
  field_simp

theorem rule53_fractional_real : rule53.HoldsF .real := by
  refine rule53_subst Laws.real fun env hc => ?_
  simp only [rule53] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using AllPowers.real (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem rule53_fractional_complex : rule53.HoldsF .complex := by
  refine rule53_subst Laws.complex fun env hc => ?_
  simp only [rule53] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using AllPowers.complex (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem listRule50_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → env "q" ≠ 0 ∧ (∀ v, P.powDefined v (env "q") → P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c" * P.pow v (env "q")) (env "q")⁻¹) ∧
      (∃ k : ℤ, env "n" * env "q" = k)) :
    AntiderivSubstHoldsF I P "x" cs listRule50.body listRule50.result listRule50.integrals listRule50.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [listRule50] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨q0, hn, ⟨k, hk⟩⟩ := hs
  simp only [one_mul]
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id _) h
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → P.powDefined (c * P.pow v q) q⁻¹ ∧ c * P.pow v q ≠ 0 ∧
      HasStrictDerivAt (fun w => P.pow (c * P.pow w q) q⁻¹) (P.pow (c * P.pow v q) q⁻¹ * v⁻¹) v ∧
      P.powDefined (P.pow (c * P.pow v q) q⁻¹) (n * q) ∧ P.pow (P.pow (c * P.pow v q) q⁻¹) (n * q) = P.pow (c * P.pow v q) n := by
    intro v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    have h3 : P.powDefined (c * P.pow v q) q⁻¹ := hn v h1 h2
    refine ⟨h3, u0, (strict_pow L.pow ((hx h1).const_mul c) h3).congr_deriv ?_, ?_, ?_⟩
    · have c0 := left_ne_zero_of_mul u0
      have V0 := right_ne_zero_of_mul u0
      generalize P.pow (c * P.pow v q) q⁻¹ = Y
      generalize P.pow v q = V at V0 ⊢
      field_simp
    · rw [hk]; exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h3)
    · rw [hk, L.pow.pow_int, ← (L.alg.mul_int _ _ k h3).2, ← hk]; congr 1; field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (c * P.pow w q) q⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨h3, u0, hd, _⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    have Y0 := L.alg.ne_zero _ _ h3
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (c * P.pow t q) q⁻¹)⁻¹, fun v => P.pow (c * P.pow v q) q⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_deriv hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨h3, u0, hd, e1, e2⟩ := hY v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ h3
  rw [← hC, e2]
  refine ⟨⟨⟨h1, q0, .inr h3⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨h1, q0, .inr h3⟩, Y0⟩, rfl⟩, ⟨.inr e1, h4⟩, ?_⟩
  generalize P.pow (c * P.pow v q) q⁻¹ = Y at Y0 ⊢
  field_simp

theorem listRule50_fractional_real : listRule50.HoldsF .real := by
  refine listRule50_subst Laws.real fun env hc => ?_
  simp only [listRule50] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using AllPowers.real (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem listRule50_fractional_complex : listRule50.HoldsF .complex := by
  refine listRule50_subst Laws.complex fun env hc => ?_
  simp only [listRule50] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using AllPowers.complex (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem rule55_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → env "n" ≠ 0 ∧ env "q" ≠ 0 ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c") (env "n") ∧
      P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ ∧
      P.powDefined (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") ∧
      P.pow (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") = P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) :
    AntiderivSubstHoldsF I P "x" cs rule55.body rule55.result rule55.integrals rule55.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [rule55] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨n0, q0, hs⟩ := hs
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id _) h
  have nq0 := mul_ne_zero n0 q0
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n →
      HasStrictDerivAt (fun w => P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹) (P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹) v ∧ P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ ≠ 0 := by
    intro v h1 h2
    obtain ⟨h3, h4, -⟩ := hs v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨(strict_pow L.pow ((strict_pow L.pow ((hx h1).const_mul c) h2).mul_const (P.pow c n)⁻¹) h4).congr_deriv ?_, L.alg.ne_zero _ _ h4⟩
    have c0 := left_ne_zero_of_mul u0
    have V0 := right_ne_zero_of_mul u0
    have C0 := L.alg.ne_zero _ _ h3
    have X0 := L.alg.ne_zero _ _ h2
    generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y
    generalize P.pow (c * P.pow v q) n = X at X0 ⊢
    generalize P.pow v q = V at V0 ⊢
    generalize P.pow c n = K at C0 ⊢
    field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨hd, Y0⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (P.pow (c * P.pow t q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹, fun v => P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_deriv hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨hd, Y0⟩ := hY v h1 h2
  obtain ⟨h3, h5, h6, h7⟩ := hs v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have C0 := L.alg.ne_zero _ _ h3
  have e1 : b * P.pow c n * (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) = b * P.pow (c * P.pow v q) n := by
    generalize P.pow (c * P.pow v q) n = X
    field_simp
  rw [← hC, h7, e1]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, Y0⟩, rfl⟩, ⟨⟨h3, .inr h6⟩, h4⟩, ?_⟩
  generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y at Y0 ⊢
  field_simp

theorem rule55_fractional_real : rule55.HoldsF .real := by
  refine rule55_subst Laws.real fun env hc => ?_
  simp only [rule55] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have w0 : 0 < PowerExt.real.pow (c * PowerExt.real.pow v q) n * (PowerExt.real.pow c n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos u0 _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))
  have T := TowerAt.real w0 (n * q)⁻¹ (n * q)
  refine ⟨.inl c0, .inl w0, T.1, T.2.trans ?_⟩
  rw [inv_mul_cancel₀ (mul_ne_zero n0 q0)]; exact Real.rpow_one _

theorem rule55_small_exponent_fractional_complex : rule55_small_exponent.HoldsF .complex := by
  refine rule55_subst Laws.complex fun env hc => ?_
  simp only [rule55_small_exponent] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0, h1, h2, h3, h4⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  obtain ⟨r, rfl, hr⟩ := abs_le_one_of_lt h1 h2
  obtain ⟨s, hs, hs1⟩ := abs_le_one_of_lt h3 h4
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have hv := slit_of_monomial γ0 (by simpa using q0) hr h1 (h2.resolve_right fun h => hn h.2)
  have M := MonomialAt.complex γ0 hv hr
  have K0 := Laws.complex.alg.ne_zero _ _ (M.coeff n)
  have w : PowerExt.complex.pow (γ * PowerExt.complex.pow v r) n * (PowerExt.complex.pow γ n)⁻¹ = PowerExt.complex.pow v (s : ℂ) := by
    rw [M.pow, ← hs, mul_comm n]; field_simp
  have T := TowerAt.complex hv hs1
  have y : PowerExt.complex.pow (PowerExt.complex.pow v (s : ℂ)) (s : ℂ)⁻¹ = v := by
    rw [(T _).2, mul_inv_cancel₀ (hs ▸ mul_ne_zero n0 q0)]; exact Complex.cpow_one v
  rw [w, hs, y]
  exact ⟨M.coeff n, (T _).1, M.base _, rfl⟩

theorem listRule51_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → env "n" ≠ 0 ∧ env "q" ≠ 0 ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c") (env "n") ∧
      P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ ∧
      P.powDefined (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") ∧
      P.pow (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") = P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) :
    AntiderivSubstHoldsF I P "x" cs listRule51.body listRule51.result listRule51.integrals listRule51.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [listRule51] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨n0, q0, hs⟩ := hs
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id _) h
  have nq0 := mul_ne_zero n0 q0
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n →
      HasStrictDerivAt (fun w => P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹) (P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹) v ∧ P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ ≠ 0 := by
    intro v h1 h2
    obtain ⟨h3, h4, -⟩ := hs v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨(strict_pow L.pow ((strict_pow L.pow ((hx h1).const_mul c) h2).mul_const (P.pow c n)⁻¹) h4).congr_deriv ?_, L.alg.ne_zero _ _ h4⟩
    have c0 := left_ne_zero_of_mul u0
    have V0 := right_ne_zero_of_mul u0
    have C0 := L.alg.ne_zero _ _ h3
    have X0 := L.alg.ne_zero _ _ h2
    generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y
    generalize P.pow (c * P.pow v q) n = X at X0 ⊢
    generalize P.pow v q = V at V0 ⊢
    generalize P.pow c n = K at C0 ⊢
    field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨hd, Y0⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (P.pow (c * P.pow t q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹, fun v => P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_deriv hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨hd, Y0⟩ := hY v h1 h2
  obtain ⟨h3, h5, h6, h7⟩ := hs v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have C0 := L.alg.ne_zero _ _ h3
  have e1 : b * P.pow c n * (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) = b * P.pow (c * P.pow v q) n := by
    generalize P.pow (c * P.pow v q) n = X
    field_simp
  rw [← hC, h7, e1]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, Y0⟩, rfl⟩, ⟨⟨h3, .inr h6⟩, h4⟩, ?_⟩
  generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y at Y0 ⊢
  field_simp

theorem listRule51_fractional_real : listRule51.HoldsF .real := by
  refine listRule51_subst Laws.real fun env hc => ?_
  simp only [listRule51] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have w0 : 0 < PowerExt.real.pow (c * PowerExt.real.pow v q) n * (PowerExt.real.pow c n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos u0 _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))
  have T := TowerAt.real w0 (n * q)⁻¹ (n * q)
  refine ⟨.inl c0, .inl w0, T.1, T.2.trans ?_⟩
  rw [inv_mul_cancel₀ (mul_ne_zero n0 q0)]; exact Real.rpow_one _

theorem listRule51_small_exponent_fractional_complex : listRule51_small_exponent.HoldsF .complex := by
  refine listRule51_subst Laws.complex fun env hc => ?_
  simp only [listRule51_small_exponent] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0, h1, h2, h3, h4⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  obtain ⟨r, rfl, hr⟩ := abs_le_one_of_lt h1 h2
  obtain ⟨s, hs, hs1⟩ := abs_le_one_of_lt h3 h4
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have hv := slit_of_monomial γ0 (by simpa using q0) hr h1 (h2.resolve_right fun h => hn h.2)
  have M := MonomialAt.complex γ0 hv hr
  have K0 := Laws.complex.alg.ne_zero _ _ (M.coeff n)
  have w : PowerExt.complex.pow (γ * PowerExt.complex.pow v r) n * (PowerExt.complex.pow γ n)⁻¹ = PowerExt.complex.pow v (s : ℂ) := by
    rw [M.pow, ← hs, mul_comm n]; field_simp
  have T := TowerAt.complex hv hs1
  have y : PowerExt.complex.pow (PowerExt.complex.pow v (s : ℂ)) (s : ℂ)⁻¹ = v := by
    rw [(T _).2, mul_inv_cancel₀ (hs ▸ mul_ne_zero n0 q0)]; exact Complex.cpow_one v
  rw [w, hs, y]
  exact ⟨M.coeff n, (T _).1, M.base _, rfl⟩

theorem rule54_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hD : ReadsDenominator I)
    {cs : List Cond} (hs : ∀ env : String → 𝕜, Conds I P env cs → (∃ q₀ : ℚ, env "n" = q₀) ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → MonomialAt P (env "c") v (env "q") ∧ ∀ k : ℕ, k ≠ 0 → TowerAt P v (k : 𝕜)⁻¹) :
    AntiderivSubstHoldsF I P "x" cs rule54.body rule54.result rule54.integrals rule54.substs := by
  refine L.subst_value fun env hc => ?_
  have hs := hs env hc
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "n" = q₀ → _ := fun A q₀ hq => ReadsDenominator.eval (P := P) hD (A := A) (m := "n") hq
  simp only [rule54]
  read_rule at den ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hs ⊢
  obtain ⟨⟨q₀, hq⟩, hs⟩ := hs
  obtain ⟨d1, d2⟩ := den (fun _ => n) q₀ hq
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have e1 : (q₀.den : 𝕜) + -1 = ((q₀.den - 1 : ℤ) : 𝕜) := by push_cast; ring
  simp only [d1, d2, one_mul, mul_one, true_and, e1]
  generalize hκ : (q₀.den : 𝕜) = κ at k0 ⊢
  refine ⟨1, fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹, fun v => rfl, fun t hF => ?_⟩
  have key : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → MonomialAt P c v q ∧ TowerAt P v κ⁻¹ ∧
      P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹ = P.pow v κ⁻¹ := by
    intro v h1 h2
    obtain ⟨M, T⟩ := hs v h1 h2
    have T := hκ ▸ T q₀.den q₀.den_ne_zero
    refine ⟨M, T, ?_⟩
    rw [M.pow, (T _).2, show q * κ⁻¹ = κ⁻¹ + κ⁻¹ * (q + -1) by ring, (L.alg.add _ _ _ (M.base _) (M.base _)).2]
    have a1 := L.alg.ne_zero _ _ (M.coeff κ⁻¹)
    have a2 := L.alg.ne_zero _ _ (M.base (κ⁻¹ * (q + -1)))
    generalize P.pow c κ⁻¹ = A at a1 ⊢
    generalize P.pow v (κ⁻¹ * (q + -1)) = B at a2 ⊢
    field_simp
  have hN := hF.self_of_nhds
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN
  obtain ⟨M, T, e⟩ := key t h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ (M.base κ⁻¹)
  have hd : HasStrictDerivAt (fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹)
      (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) t := by
    refine ((strict_pow L.pow (hasStrictDerivAt_id t) (M.base κ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards [hF] with v hv
      exact (key v hv.1.1 hv.1.2).2.2.symm
  have pk : P.pow (P.pow t κ⁻¹) κ = t := by rw [(T _).2, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have pd : P.powDefined (P.pow t κ⁻¹) κ := (T _).1
  have C0 := L.alg.ne_zero _ _ (M.coeff n)
  have e2 : b * P.pow c n * P.pow t (n * q) = b * P.pow (c * P.pow t q) n := by rw [M.pow, mul_comm q n]; ring
  have e3 : κ * P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) = 1 := by
    have : P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹ = t := by
      rw [L.pow.pow_int, ← zpow_add_one₀ Y0, sub_add_cancel, ← L.pow.pow_int, Int.cast_natCast, hκ, pk]
    calc _ = κ * κ⁻¹ * (P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹) * t⁻¹ := by ring
      _ = 1 := by rw [this, mul_inv_cancel₀ k0, one_mul, mul_inv_cancel₀ v0]
  refine ⟨_, ?_, hd, mul_ne_zero (mul_ne_zero (inv_ne_zero k0) Y0) (inv_ne_zero v0), ?_, ?_, fun z => (one_mul z).symm⟩
  · exact ⟨⟨h1, k0, .inr (M.dom _)⟩, ⟨⟨k0, .inr (M.coeff _)⟩, ⟨k0, .inr (M.base _)⟩, (T _).1⟩, mul_ne_zero (L.alg.ne_zero _ _ (M.coeff _)) (L.alg.ne_zero _ _ (T _).1)⟩
  · dsimp only
    rw [e, pk, e2]
    exact ⟨L.pow.int_defined _ _ Y0, ⟨M.coeff n, pd, .inr (M.base _)⟩, h3⟩
  · dsimp only
    rw [e, pk, e2, one_mul]
    generalize P.pow (a + b * P.pow (c * P.pow t q) n) p = F
    
    linear_combination -(F) * e3

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real := by
  refine ⟨by simp [Supported, rule54.heads, Heads.denominator], fun E hE =>
    rule54_subst (Laws.realWith E) (hE Heads.denominator (by simp [rule54.heads]) _ rfl) fun env hc => ?_⟩
  simp only [rule54] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, hq⟩ := hc
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have v0 := pos_of_odd hq h1 ((mul_pos_iff_of_pos_left c0).1 u0)
  exact ⟨.realWith E (.real c0 v0 q), fun k _ => .realWith E (.real v0 _)⟩

theorem rule54_small_exponent_v2fractional_complex : CRule.HoldsFX rule54_small_exponent.heads rule54_small_exponent .complex := by
  refine ⟨by simp [Supported, rule54_small_exponent.heads, Heads.denominator], fun E hE =>
    rule54_subst (Laws.complexWith E) (hE Heads.denominator (by simp [rule54_small_exponent.heads]) _ rfl) fun env hc => ?_⟩
  simp only [rule54_small_exponent] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, q0, h1, h2⟩ := hc
  obtain ⟨r, rfl, hr1⟩ := abs_le_one_of_lt h1 h2
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have hv := slit_of_monomial γ0 (by simpa using q0) hr1 h1 (h2.resolve_right fun h => hn h.2)
  refine ⟨.complexWith E (.complex γ0 hv hr1), fun k hk => .complexWith E ?_⟩
  have := TowerAt.complex hv (r := (k : ℝ)⁻¹) (by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk))
  simpa using this

theorem listRule65_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hD : ReadsDenominator I)
    {cs : List Cond} (hs : ∀ env : String → 𝕜, Conds I P env cs → (∃ q₀ : ℚ, env "n" = q₀) ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → MonomialAt P (env "c") v (env "q") ∧ ∀ k : ℕ, k ≠ 0 → TowerAt P v (k : 𝕜)⁻¹) :
    AntiderivSubstHoldsF I P "x" cs listRule65.body listRule65.result listRule65.integrals listRule65.substs := by
  refine L.subst_value fun env hc => ?_
  have hs := hs env hc
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "n" = q₀ → _ := fun A q₀ hq => ReadsDenominator.eval (P := P) hD (A := A) (m := "n") hq
  simp only [listRule65]
  read_rule at den ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hs ⊢
  obtain ⟨⟨q₀, hq⟩, hs⟩ := hs
  obtain ⟨d1, d2⟩ := den (fun _ => n) q₀ hq
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have e1 : (q₀.den : 𝕜) + -1 = ((q₀.den - 1 : ℤ) : 𝕜) := by push_cast; ring
  simp only [d1, d2, one_mul, mul_one, true_and, e1]
  generalize hκ : (q₀.den : 𝕜) = κ at k0 ⊢
  refine ⟨1, fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹, fun v => rfl, fun t hF => ?_⟩
  have key : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → MonomialAt P c v q ∧ TowerAt P v κ⁻¹ ∧
      P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹ = P.pow v κ⁻¹ := by
    intro v h1 h2
    obtain ⟨M, T⟩ := hs v h1 h2
    have T := hκ ▸ T q₀.den q₀.den_ne_zero
    refine ⟨M, T, ?_⟩
    rw [M.pow, (T _).2, show q * κ⁻¹ = κ⁻¹ + κ⁻¹ * (q + -1) by ring, (L.alg.add _ _ _ (M.base _) (M.base _)).2]
    have a1 := L.alg.ne_zero _ _ (M.coeff κ⁻¹)
    have a2 := L.alg.ne_zero _ _ (M.base (κ⁻¹ * (q + -1)))
    generalize P.pow c κ⁻¹ = A at a1 ⊢
    generalize P.pow v (κ⁻¹ * (q + -1)) = B at a2 ⊢
    field_simp
  have hN := hF.self_of_nhds
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN
  obtain ⟨M, T, e⟩ := key t h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ (M.base κ⁻¹)
  have hd : HasStrictDerivAt (fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹)
      (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) t := by
    refine ((strict_pow L.pow (hasStrictDerivAt_id t) (M.base κ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards [hF] with v hv
      exact (key v hv.1.1 hv.1.2).2.2.symm
  have pk : P.pow (P.pow t κ⁻¹) κ = t := by rw [(T _).2, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have pd : P.powDefined (P.pow t κ⁻¹) κ := (T _).1
  have C0 := L.alg.ne_zero _ _ (M.coeff n)
  have e2 : b * P.pow c n * P.pow t (n * q) = b * P.pow (c * P.pow t q) n := by rw [M.pow, mul_comm q n]; ring
  have e3 : κ * P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) = 1 := by
    have : P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹ = t := by
      rw [L.pow.pow_int, ← zpow_add_one₀ Y0, sub_add_cancel, ← L.pow.pow_int, Int.cast_natCast, hκ, pk]
    calc _ = κ * κ⁻¹ * (P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹) * t⁻¹ := by ring
      _ = 1 := by rw [this, mul_inv_cancel₀ k0, one_mul, mul_inv_cancel₀ v0]
  refine ⟨_, ?_, hd, mul_ne_zero (mul_ne_zero (inv_ne_zero k0) Y0) (inv_ne_zero v0), ?_, ?_, fun z => (one_mul z).symm⟩
  · exact ⟨⟨h1, k0, .inr (M.dom _)⟩, ⟨⟨k0, .inr (M.coeff _)⟩, ⟨k0, .inr (M.base _)⟩, (T _).1⟩, mul_ne_zero (L.alg.ne_zero _ _ (M.coeff _)) (L.alg.ne_zero _ _ (T _).1)⟩
  · dsimp only
    rw [e, pk, e2]
    exact ⟨L.pow.int_defined _ _ Y0, ⟨M.coeff n, pd, .inr (M.base _)⟩, h3⟩
  · dsimp only
    rw [e, pk, e2, one_mul]
    generalize P.pow (a + b * P.pow (c * P.pow t q) n) p = F
    
    linear_combination -(F) * e3

theorem listRule65_v2fractional_real : CRule.HoldsFX listRule65.heads listRule65 .real := by
  refine ⟨by simp [Supported, listRule65.heads, Heads.denominator], fun E hE =>
    listRule65_subst (Laws.realWith E) (hE Heads.denominator (by simp [listRule65.heads]) _ rfl) fun env hc => ?_⟩
  simp only [listRule65] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, hq⟩ := hc
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have v0 := pos_of_odd hq h1 ((mul_pos_iff_of_pos_left c0).1 u0)
  exact ⟨.realWith E (.real c0 v0 q), fun k _ => .realWith E (.real v0 _)⟩

theorem listRule65_small_exponent_v2fractional_complex : CRule.HoldsFX listRule65_small_exponent.heads listRule65_small_exponent .complex := by
  refine ⟨by simp [Supported, listRule65_small_exponent.heads, Heads.denominator], fun E hE =>
    listRule65_subst (Laws.complexWith E) (hE Heads.denominator (by simp [listRule65_small_exponent.heads]) _ rfl) fun env hc => ?_⟩
  simp only [listRule65_small_exponent] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, q0, h1, h2⟩ := hc
  obtain ⟨r, rfl, hr1⟩ := abs_le_one_of_lt h1 h2
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have hv := slit_of_monomial γ0 (by simpa using q0) hr1 h1 (h2.resolve_right fun h => hn h.2)
  refine ⟨.complexWith E (.complex γ0 hv hr1), fun k hk => .complexWith E ?_⟩
  have := TowerAt.complex hv (r := (k : ℝ)⁻¹) (by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk))
  simpa using this

theorem rule53_positive_coefficient_fractional_real : rule53_positive_coefficient.HoldsF .real := by
  refine rule53_subst Laws.real (cs := rule53_positive_coefficient.conditions) fun env hc => ?_
  simp only [rule53_positive_coefficient, rule53] at hc
  read_rule at hc
  have key : ∀ v, PowerExt.real.powDefined v (env "q") → 0 < env "c" * PowerExt.real.pow v (env "q") := fun v h => mul_pos hc.2.1 (by
    rcases h with h | ⟨v0, k, hk⟩
    · exact Real.rpow_pos_of_pos h _
    · obtain ⟨j, hj⟩ := hc.2.2.1.resolve_left fun h => h ⟨k, hk⟩
      have e : k = 2 * j := by
        have : (k : ℝ) = 2 * j := by rw [← hj, ← hk]; ring
        exact_mod_cast this
      rw [hk, Laws.real.pow.pow_int, e, zpow_mul]
      exact zpow_pos (by positivity) _)
  exact ⟨hc.2.2.2, fun v h _ => .inl (key v h), hc.1⟩

theorem listRule50_positive_coefficient_fractional_real : listRule50_positive_coefficient.HoldsF .real := by
  refine listRule50_subst Laws.real (cs := listRule50_positive_coefficient.conditions) fun env hc => ?_
  simp only [listRule50_positive_coefficient, listRule50] at hc
  read_rule at hc
  have key : ∀ v, PowerExt.real.powDefined v (env "q") → 0 < env "c" * PowerExt.real.pow v (env "q") := fun v h => mul_pos hc.2.1 (by
    rcases h with h | ⟨v0, k, hk⟩
    · exact Real.rpow_pos_of_pos h _
    · obtain ⟨j, hj⟩ := hc.2.2.1.resolve_left fun h => h ⟨k, hk⟩
      have e : k = 2 * j := by
        have : (k : ℝ) = 2 * j := by rw [← hj, ← hk]; ring
        exact_mod_cast this
      rw [hk, Laws.real.pow.pow_int, e, zpow_mul]
      exact zpow_pos (by positivity) _)
  exact ⟨hc.2.2.2, fun v h _ => .inl (key v h), hc.1⟩

end OSR.Rubi.S1_1_3_1
