module

public import OSR.Rubi.C1.S1_2_2_1.Stated2
public import OSR.Toolkit.QuarticPolynomials
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.2.1: linear substitution that removes a term

Rules with `y = α + β x`.
-/

namespace OSR.Rubi.S1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem listRule19_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" listRule19.conditions listRule19.body listRule19.result listRule19.integrals listRule19.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [listRule19] at hc ⊢
  read_rule at hc ⊢
  generalize env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPoly { val := fun v => I.ext.fn "P4" [v], dom := fun v => I.ext.fnDefined "P4" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq hX (f := { val := fun v => I.ext.fn "P4" [v], dom := fun v => I.ext.fnDefined "P4" [v] }) 4 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_four hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  have d4 := (coeff_eq hC hf 4 (Nat.cast_ofNat (n := 4)).symm).1
  dsimp only [Heads.coefficient] at hv d0 d1 d2 d3 d4
  simp only [s1, d0, d1, d2, d3, d4, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3 d4
  generalize I.ext.bind _ [fun v => I.ext.fn "P4" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P4" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P4" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P4" [v]] [3] = c3 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P4" [v]] [4] = c4 at hv hr ⊢
  obtain ⟨c40, hq⟩ := hr
  refine ⟨1, fun v => c3 * (4 * c4)⁻¹ + v, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => c3 * (4 * c4)⁻¹ + v) 1 t := (hasStrictDerivAt_id t).const_add _
  dsimp only
  have h1 : c1 = (4 * c2 * c3 * c4 - c3 ^ 3) * (8 * c4 ^ 2)⁻¹ := by field_simp; linear_combination hq
  have e1 : c0 + c3 ^ 4 * (256 * c4 ^ 3)⁻¹ + -1 * c1 * c3 * (8 * c4)⁻¹ + (c2 + -1 * 3 * c3 ^ 2 * (8 * c4)⁻¹) * (c3 * (4 * c4)⁻¹ + t) ^ 2 + c4 * (c3 * (4 * c4)⁻¹ + t) ^ 4 = I.ext.fn "P4" [t] := by
    rw [hv, h1]; field_simp; ring
  rw [e1]
  exact ⟨mul_ne_zero (by norm_num) c40, hd, one_ne_zero, ⟨⟨⟨mul_ne_zero (by norm_num) (pow_ne_zero 3 c40), mul_ne_zero (by norm_num) c40⟩, mul_ne_zero (by norm_num) c40⟩, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem listRule19_v2fractional_real : CRule.HoldsFX listRule19.heads listRule19 .real :=
  ⟨by simp [Supported, listRule19.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    listRule19_subst (Laws.realWith E) (hE Heads.polyQ (by simp [listRule19.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule19.heads]) _ rfl) (hE Heads.exponent (by simp [listRule19.heads]) _ rfl)⟩

theorem listRule19_v2fractional_complex : CRule.HoldsFX listRule19.heads listRule19 .complex :=
  ⟨by simp [Supported, listRule19.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    listRule19_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [listRule19.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule19.heads]) _ rfl) (hE Heads.exponent (by simp [listRule19.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_2_1
