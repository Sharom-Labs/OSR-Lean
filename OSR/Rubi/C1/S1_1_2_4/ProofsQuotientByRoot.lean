module

public import OSR.Rubi.C1.S1_1_2_4.Stated2
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.MonomialOverRoot
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.4: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `Laws.subst_local`.
-/

namespace OSR.Rubi.S1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule56_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals rule56.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "p" = q₀ → _ := fun A q₀ hq => ReadsDenominator.eval (P := P) D (A := A) (m := "p") hq
  simp only [rule56] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "p" = p, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "q" = q at hc hF den ⊢
  obtain ⟨⟨q₀, hq⟩, ⟨s, hs⟩, ⟨j, rfl⟩, a0⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => p) q₀ hq
  have sq : ∀ u : 𝕜, u ^ 2 = P.pow u 2 := fun u => by simpa using (L.pow.pow_int u 2).symm
  simp only [sq, d1, d2, one_mul, mul_one, true_and] at hF ⊢
  have e1 : (q₀.den : 𝕜) * (m + 1) * 2⁻¹ + -1 = (((q₀.den : ℤ) * s - q₀.num - 1 : ℤ) : 𝕜) := by
    have := Rat.cast_def (K := 𝕜) q₀
    have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
    push_cast
    rw [← hs, hq, this]
    field_simp
    ring
  have e2 : p + (j : 𝕜) + (m + 1) * 2⁻¹ + 1 = ((s + j + 1 : ℤ) : 𝕜) := by push_cast; rw [← hs]; ring
  have e3 : ∀ u : 𝕜, P.pow u (q₀.den : 𝕜) = u ^ q₀.den := fun u => by simpa using L.pow.pow_int u q₀.den
  simp only [e1, hs, e2, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q₀.den : 𝕜) * a ^ s * 2⁻¹, fun v => 2 * (q₀.den : 𝕜)⁻¹ * a * (P.pow v (2 * (q₀.den : 𝕜)⁻¹) *
    (P.pow (a + b * P.pow v 2) (q₀.den : 𝕜)⁻¹)⁻¹) * v⁻¹ *
    (a + b * P.pow v 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v 2 := by simpa using L.pow.int_defined v 2 (L.pow.ne_zero _ _ hm)
  have h1 : P.powDefined (a + b * P.pow v 2) p := by simp only [hv]
  have r := L.rootQuotient (b := b) hq two_ne_zero a0 hm hn h1 hs
  have r1 := L.alg.root_defined L.pow (hq ▸ h1)
  have w1 := L.quotient_exponents two_ne_zero hm hn (hq ▸ hs)
  have y0 := r.ne_zero
  have aD : a * (a + b * P.pow v 2)⁻¹ ≠ 0 :=
    mul_ne_zero r.a0 (inv_ne_zero r.D0)
  have u1 := r.one_sub
  have yd : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z y0
  have ad : ∀ z : ℤ, _ := fun z => L.pow.int_defined _ z aD
  have a1' := L.pow.int_defined _ s r.a0
  have k3 := yd q₀.den
  rw [Int.cast_natCast] at k3
  have fin := r.integrand (s := s) (j := (q₀.den : ℤ) * s - q₀.num) (e := q₀.num) (by ring)
  have c0 : c + -1 * (b * c + -1 * a * d) * (P.pow v (2 * (q₀.den : 𝕜)⁻¹) * (P.pow (a + b * P.pow v 2) (q₀.den : 𝕜)⁻¹)⁻¹) ^ q₀.den =
      (c + d * P.pow v 2) * (a * (a + b * P.pow v 2)⁻¹) := by
    have hy := r.pow
    have D0 := r.D0
    clear * - hy D0
    rw [hy]
    generalize P.pow v 2 = X at *
    field_simp
    ring
  have C0 : c + d * P.pow v 2 ≠ 0 := L.pow.ne_zero _ (j : 𝕜) (by simp only [hv])
  have cD : (c + d * P.pow v 2) * (a * (a + b * P.pow v 2)⁻¹) ≠ 0 := mul_ne_zero C0 aD
  have cd := L.pow.int_defined _ j cD
  have k0 := r.k0
  refine ⟨⟨?_, r.deriv⟩, ?_, ?_, ?_⟩
  on_goal 4 =>
    rw [w1.2.2, mul_inv_cancel_right₀ r.v0, ← L.pow_eq_root hq h1] at fin
    simp only [u1, c0]
    rw [fin, mul_zpow (c + d * P.pow v 2) _ j, show s + j + 1 = (s + 1) + j by ring, zpow_add₀ aD (s + 1) j]
    have hj := zpow_ne_zero j aD
    generalize (a * (a + b * P.pow v 2)⁻¹) ^ j = T at *
    generalize (a * (a + b * P.pow v 2)⁻¹) ^ (s + 1) = T' at *
    generalize (c + d * P.pow v 2) ^ j = T₂ at *
    have e4 : T * T⁻¹ = 1 := mul_inv_cancel₀ hj
    rw [mul_inv, show ∀ A Y : 𝕜, A * (T₂ * T) * (T'⁻¹ * T⁻¹) * Y = A * T'⁻¹ * Y * T₂ * (T * T⁻¹) from fun A Y => by ring, e4]
    ring
  all_goals simp only [c0, cD, cd, hv, h1, r.R0, k0, r.a0, r.N0, y0, aD, a1', yd, ad, k3, u1, r1, w1.1, zpow_ne_zero, ne_eq, not_false_eq_true, and_self, or_true, true_and, and_true]

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads, Heads.denominator], fun E hE =>
    rule56_subst (Laws.realWith E) (hE Heads.denominator (by simp [rule56.heads]) _ rfl)⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads, Heads.denominator], fun E hE =>
    rule56_subst (Laws.complexWith E) (hE Heads.denominator (by simp [rule56.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_2_4
