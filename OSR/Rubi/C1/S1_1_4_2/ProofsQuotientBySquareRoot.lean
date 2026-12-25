module

public import OSR.Rubi.C1.S1_1_4_2.Stated
public import OSR.Toolkit.SquareRootSubstitution
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.4.2: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi.S1_1_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule17_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule17] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n at hc hF ⊢
  obtain ⟨rfl, nj, b0⟩ := hc
  refine ⟨-2 * (n + -1 * j)⁻¹, fun v => P.pow v (j * 2⁻¹) * b * P.pow v n * (n + -1 * j) * (-2⁻¹) * v⁻¹ *
    (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 3)⁻¹, ?_⟩
  have n0 : n + -1 * j ≠ 0 := fun h => nj (by linear_combination h)
  filter_upwards [hF] with v h
  obtain ⟨h0, ⟨⟨h1, h2⟩, r⟩, r0⟩ := h
  have v0 := L.pow.ne_zero _ _ h1
  have T0 := L.alg.ne_zero _ _ h2
  have h3 : P.powDefined v (j * 2⁻¹) := L.pow.defined_of_eq 1 h0 (by push_cast; ring)
  have X0 := L.alg.ne_zero _ _ h3
  have e1 : P.pow v (j * 2⁻¹ + -1 * 1) = P.pow v (j * 2⁻¹) * v⁻¹ := by
    rw [L.pow.pow_eq (p := j * 2⁻¹) (-1) v0 (by push_cast; ring), zpow_neg_one]
  have e2 : P.pow v j = P.pow v (j * 2⁻¹) ^ 2 := by
    rw [sq, ← (L.alg.add _ _ _ h3 h3).2]; congr 1; ring
  have hp1 : ∀ {p : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id v) h
  have hD : HasStrictDerivAt (fun w => a * P.pow w j + b * P.pow w n)
      (a * (j * P.pow v j * 1 / v) + b * (n * P.pow v n * 1 / v)) v :=
    ((hp1 h1).const_mul a).fun_add ((hp1 h2).const_mul b)
  have hd := (L.strict_over_sqrt Q (hp1 h3) hD r r0).congr_deriv
    (g' := P.pow v (j * 2⁻¹) * b * P.pow v n * (n + -1 * j) * (-2⁻¹) * v⁻¹ *
      (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 3)⁻¹)
    (by field_simp; ring)
  have sq := Q.sq _ r
  have e : 1 + -1 * a * (P.pow v (j * 2⁻¹) * (I.root (a * P.pow v j + b * P.pow v n) 2)⁻¹) ^ 2 =
      b * P.pow v n * (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 2)⁻¹ := by
    generalize I.root (a * P.pow v j + b * P.pow v n) 2 = R at sq r0 ⊢
    rw [e2] at sq
    generalize P.pow v (j * 2⁻¹) = X at sq ⊢
    field_simp
    linear_combination sq
  rw [e, e1]
  have k1 : b * P.pow v n * (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero b0 T0) (inv_ne_zero (pow_ne_zero 2 r0))
  refine ⟨⟨⟨h3, ⟨⟨h1, h2⟩, r⟩, r0⟩, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X0 b0) T0) n0)
    (by norm_num)) (inv_ne_zero v0) |> fun h => mul_ne_zero h (inv_ne_zero (pow_ne_zero 3 r0))⟩, ⟨n0, rfl⟩, k1, ?_⟩
  generalize n + -1 * j = N at n0 ⊢
  generalize P.pow v (j * 2⁻¹) = X at X0 ⊢
  field_simp

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_subst Laws.real (.real _) NearLaws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_subst Laws.complex (.complex _) NearLaws.complex

end OSR.Rubi.S1_1_4_2
