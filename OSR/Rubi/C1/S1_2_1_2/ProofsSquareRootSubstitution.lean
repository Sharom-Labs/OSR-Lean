module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.1.2: substitution of a square root

Rules with `y = √(α + β x)`.
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem listRule89_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (R : PowersOfRoots I P) (T : AllPowers P) :
    AntiderivSubstHoldsF I P "x" listRule89.conditions listRule89.body listRule89.result listRule89.integrals listRule89.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [listRule89] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have hq := hc
  have key := L.sqrt_linear Q R T (α := 0) (β := 1) hq one_ne_zero (hF.mono fun v h => by simpa using h.1)
  simp only [zero_add, one_mul] at key
  refine ⟨2, fun v => 2⁻¹ * (I.root v 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨h1, h2, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  have e : a + b * I.root v 2 ^ 2 + c * I.root v 2 ^ 4 = a + b * v + c * v ^ 2 := by
    rw [show I.root v 2 ^ 4 = (I.root v 2 ^ 2) ^ 2 by ring, sq]
  rw [e, p2]
  refine ⟨⟨r, hd, mul_ne_zero (by norm_num) (inv_ne_zero Y0)⟩, rfl, ⟨.inr p1, h2, h3⟩, ?_⟩
  field_simp

theorem listRule89_fractional_real : listRule89.HoldsF .real := listRule89_subst Laws.real (.real _) (.realWith Interp.real.ext) AllPowers.real

theorem listRule89_fractional_complex : listRule89.HoldsF .complex := listRule89_subst Laws.complex (.complex _) (.complexWith Interp.complex.ext) AllPowers.complex

end OSR.Rubi.S1_2_1_2
