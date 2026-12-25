module

public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.1.3: substitution of a square root

Rules with `y = √(α + β x)`.
-/

namespace OSR.Rubi.S1_2_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule12_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (R : PowersOfRoots I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals rule12.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule12] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨hq, ⟨i, rfl⟩, ⟨j, rfl⟩, e0⟩ := hc
  have key := L.sqrt_linear Q R T (α := d) (β := e) hq e0 (hF.mono fun v h => h.1.1)
  refine ⟨2 * (P.pow e ((i : 𝕜) + 2 * j + 1))⁻¹, fun v => e * 2⁻¹ * (I.root (d + e * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  rw [show I.root (d + e * v) 2 ^ 4 = (I.root (d + e * v) 2 ^ 2) ^ 2 by ring, sq, p2]
  obtain ⟨g1, g2⟩ := L.int_scale (U := e * f + -1 * d * g + g * (d + e * v)) (s := e) h2 e0 (by ring)
  obtain ⟨l1, l2⟩ := L.int_scale (U := c * d ^ 2 + -1 * b * d * e + a * e ^ 2 + -1 * (2 * c * d + -1 * b * e) * (d + e * v) + c * (d + e * v) ^ 2) (s := e ^ 2) h3 (pow_ne_zero 2 e0) (by ring)
  have c1 : (i : 𝕜) + 2 * j + 1 = ((i + 2 * j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have c2 : e ^ (i + 2 * j + 1) = e ^ i * (e ^ 2) ^ j * e := by
    rw [zpow_add_one₀ e0, zpow_add₀ e0, zpow_mul]; norm_cast
  have z1 := zpow_ne_zero i e0
  have z2 := zpow_ne_zero j (pow_ne_zero 2 e0)
  rw [c1, L.pow.pow_int e, c2, g2, l2]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero e0 (by norm_num)) (inv_ne_zero Y0)⟩,
    ⟨⟨.inr (L.pow.int_defined _ _ e0), mul_ne_zero (mul_ne_zero z1 z2) e0⟩, rfl⟩, ⟨⟨.inr p1, g1⟩, l1⟩, ?_⟩
  field_simp

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_subst Laws.real (.real _) (.realWith Interp.real.ext) AllPowers.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_subst Laws.complex (.complex _) (.complexWith Interp.complex.ext) AllPowers.complex

end OSR.Rubi.S1_2_1_3
