module

public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.C1.S1_3_1.Stated2
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.3.1: linear substitution that removes a term

Rules with `y = α + β x`.
-/

namespace OSR.Rubi.S1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule17_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [rule17] at hc ⊢
  read_rule at hc ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at hc ⊢
  obtain ⟨h0, c0, d0⟩ := hc
  refine ⟨1, fun v => v + c * (3 * d)⁻¹, fun v => by read_rule, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  read_rule at hF ⊢
  have e1 : (3 * d * e + -1 * c * f) * (3 * d)⁻¹ + f * (t + c * (3 * d)⁻¹) = e + f * t := by field_simp; ring
  have hb : b = c ^ 2 * (3 * d)⁻¹ := by field_simp; linear_combination -h0
  have e2 : a + -1 * b ^ 2 * (3 * c)⁻¹ + d * (t + c * (3 * d)⁻¹) ^ 3 = a + b * t + c * t ^ 2 + d * t ^ 3 := by
    rw [hb]; field_simp; ring
  rw [e1, e2]
  exact ⟨mul_ne_zero three_ne_zero d0, (hasStrictDerivAt_id t).add_const _, one_ne_zero,
    ⟨⟨mul_ne_zero three_ne_zero d0, hF.1⟩, mul_ne_zero three_ne_zero c0, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_subst Laws.real (.real _) NearLaws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_subst Laws.complex (.complex _) NearLaws.complex

theorem rule8_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [rule8] at hc ⊢
  read_rule at hc ⊢
  generalize env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPoly { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq hX (f := { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] }) 3 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_three hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2 d3
  simp only [s1, d0, d1, d2, d3, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at hv hr ⊢
  obtain ⟨c30, hq, c20⟩ := hr
  refine ⟨1, fun v => c2 * (3 * c3)⁻¹ + v, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => c2 * (3 * c3)⁻¹ + v) 1 t := (hasStrictDerivAt_id t).const_add _
  dsimp only
  have h1 : c1 = c2 ^ 2 * (3 * c3)⁻¹ := by field_simp; linear_combination -hq
  have e1 : c0 + -1 * c1 ^ 2 * (3 * c2)⁻¹ + c3 * (c2 * (3 * c3)⁻¹ + t) ^ 3 = I.ext.fn "Px" [t] := by
    rw [hv, h1]; field_simp; ring
  rw [e1]
  exact ⟨mul_ne_zero three_ne_zero c30, hd, one_ne_zero, ⟨mul_ne_zero three_ne_zero c20, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule8_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule8.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule8.heads]) _ rfl) (hE Heads.exponent (by simp [rule8.heads]) _ rfl)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule8_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule8.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule8.heads]) _ rfl) (hE Heads.exponent (by simp [rule8.heads]) _ rfl)⟩

theorem rule11_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals rule11.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [rule11] at hc ⊢
  read_rule at hc ⊢
  generalize env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPoly { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq hX (f := { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] }) 3 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_three hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2 d3
  simp only [s1, d0, d1, d2, d3, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at hv hr ⊢
  have c30 := hr
  refine ⟨1, fun v => c2 * (3 * c3)⁻¹ + v, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => c2 * (3 * c3)⁻¹ + v) 1 t := (hasStrictDerivAt_id t).const_add _
  dsimp only
  have e1 : (2 * c2 ^ 3 + -1 * 9 * c1 * c2 * c3 + 27 * c0 * c3 ^ 2) * (27 * c3 ^ 2)⁻¹ + -1 * (c2 ^ 2 + -1 * 3 * c1 * c3) * (c2 * (3 * c3)⁻¹ + t) * (3 * c3)⁻¹ + c3 * (c2 * (3 * c3)⁻¹ + t) ^ 3 = I.ext.fn "Px" [t] := by
    rw [hv]; field_simp; ring
  rw [e1]
  exact ⟨mul_ne_zero three_ne_zero c30, hd, one_ne_zero, ⟨⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 c30), mul_ne_zero three_ne_zero c30⟩, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule11_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule11.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule11.heads]) _ rfl) (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule11_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule11.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule11.heads]) _ rfl) (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

theorem rule20_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [rule20] at hc ⊢
  read_rule at hc ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPoly { val := fun v => I.ext.fn "P3" [v], dom := fun v => I.ext.fnDefined "P3" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq hX (f := { val := fun v => I.ext.fn "P3" [v], dom := fun v => I.ext.fnDefined "P3" [v] }) 3 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_three hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2 d3
  simp only [s1, d0, d1, d2, d3, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [3] = c3 at hv hr ⊢
  have c30 := hr
  refine ⟨1, fun v => v + c2 * (3 * c3)⁻¹, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => v + c2 * (3 * c3)⁻¹) 1 t := (hasStrictDerivAt_id t).add_const _
  dsimp only
  have e1 : (2 * c2 ^ 3 + -1 * 9 * c1 * c2 * c3 + 27 * c0 * c3 ^ 2) * (27 * c3 ^ 2)⁻¹ + -1 * (c2 ^ 2 + -1 * 3 * c1 * c3) * (t + c2 * (3 * c3)⁻¹) * (3 * c3)⁻¹ + c3 * (t + c2 * (3 * c3)⁻¹) ^ 3 = I.ext.fn "P3" [t] := by
    rw [hv]; field_simp; ring
  have e2 : (3 * c3 * e + -1 * c2 * f) * (3 * c3)⁻¹ + f * (t + c2 * (3 * c3)⁻¹) = e + f * t := by field_simp; ring
  rw [e1, e2]
  exact ⟨mul_ne_zero three_ne_zero c30, hd, one_ne_zero, ⟨⟨mul_ne_zero three_ne_zero c30, hF.1⟩, ⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 c30), mul_ne_zero three_ne_zero c30⟩, hF.2.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule20_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl) (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule20_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl) (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

end OSR.Rubi.S1_3_1
