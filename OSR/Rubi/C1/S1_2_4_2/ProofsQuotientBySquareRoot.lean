module

public import OSR.Rubi.C1.S1_2_4_2.Stated
public import OSR.Toolkit.SquareRootSubstitution
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.4.2: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi.S1_2_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals rule3.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule3] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at hc hF ⊢
  obtain ⟨rfl, rfl, nq, D0⟩ := hc
  refine ⟨-2 * (n + -1 * q)⁻¹, fun v => P.pow v (q * 2⁻¹ + -1 * 1 + 1) * P.pow v (n + -1 * q) ^ 2 * (b ^ 2 + -1 * 4 * a * c) * (n + -1 * q) * 2⁻¹ * P.pow v (q * 2⁻¹ + -1 * 1 + 1) ^ 2 * v⁻¹ * (I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2 ^ 3)⁻¹, ?_⟩
  have n0 : n + -1 * q ≠ 0 := fun h => nq (by linear_combination h)
  filter_upwards [hF] with v h
  obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, r⟩, r0⟩ := h
  have v0 := L.pow.ne_zero _ _ h1
  have hX : P.powDefined v (q * 2⁻¹ + -1 * 1 + 1) := L.pow.defined_of_eq 1 h0 (by push_cast; ring)
  have X0 := L.alg.ne_zero _ _ hX
  have e0 : P.pow v (q * 2⁻¹ + -1 * 1) = P.pow v (q * 2⁻¹ + -1 * 1 + 1) * v⁻¹ := by
    rw [L.pow.pow_eq (p := q * 2⁻¹ + -1 * 1 + 1) (-1) v0 (by push_cast; ring), zpow_neg_one]
  have e1 : P.pow v q = P.pow v (q * 2⁻¹ + -1 * 1 + 1) ^ 2 := by
    rw [sq, ← (L.alg.add _ _ _ hX hX).2]; congr 1; ring
  have hq' : P.powDefined v (-q) := by
    rw [show -q = q * ((-1 : ℤ) : 𝕜) by push_cast; ring]
    exact (L.alg.mul_int _ _ _ h1).1
  have hW : P.powDefined v (n + -1 * q) := by
    rw [show n + -1 * q = n + -q by ring]
    exact (L.alg.add _ _ _ h2 hq').1
  have e2 : P.pow v n = P.pow v q * P.pow v (n + -1 * q) := by
    rw [← (L.alg.add _ _ _ h1 hW).2]; congr 1; ring
  have e3 : P.pow v (2 * n + -1 * q) = P.pow v q * P.pow v (n + -1 * q) ^ 2 := by
    rw [show 2 * n + -1 * q = n + (n + -1 * q) by ring, (L.alg.add _ _ _ h2 hW).2, e2]; ring
  have W0 := L.alg.ne_zero _ _ hW
  have hp1 : ∀ {p : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id v) h
  have hD : HasStrictDerivAt (fun w => a * P.pow w q + b * P.pow w n + c * P.pow w (2 * n + -1 * q))
      (a * (q * P.pow v q * 1 / v) + b * (n * P.pow v n * 1 / v) + c * ((2 * n + -1 * q) * P.pow v (2 * n + -1 * q) * 1 / v)) v :=
    ((((hp1 h1).const_mul a).fun_add ((hp1 h2).const_mul b)).fun_add ((hp1 h3).const_mul c)).congr_deriv (by simp)
  have hN : HasStrictDerivAt (fun w => P.pow w (q * 2⁻¹ + -1 * 1 + 1) * (2 * a + b * P.pow w (n + -1 * q)))
      (((q * 2⁻¹ + -1 * 1 + 1) * P.pow v (q * 2⁻¹ + -1 * 1 + 1) * 1 / v) * (2 * a + b * P.pow v (n + -1 * q)) + P.pow v (q * 2⁻¹ + -1 * 1 + 1) * (b * ((n + -1 * q) * P.pow v (n + -1 * q) * 1 / v))) v :=
    ((hp1 hX).fun_mul (((hp1 hW).const_mul b).const_add (2 * a)))
  have sq := Q.sq _ r
  have hd := (L.strict_over_sqrt Q hN hD r r0).congr_deriv (g' := P.pow v (q * 2⁻¹ + -1 * 1 + 1) * P.pow v (n + -1 * q) ^ 2 * (b ^ 2 + -1 * 4 * a * c) * (n + -1 * q) * 2⁻¹ * P.pow v (q * 2⁻¹ + -1 * 1 + 1) ^ 2 * v⁻¹ * (I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2 ^ 3)⁻¹) (by
    rw [e3, e2, e1]; generalize P.pow v (q * 2⁻¹ + -1 * 1 + 1) = X at X0 ⊢
    generalize P.pow v (n + -1 * q) = W at W0 ⊢; field_simp; ring)
  have e : 4 * a + -1 * (P.pow v (q * 2⁻¹ + -1 * 1 + 1) * (2 * a + b * P.pow v (n + -1 * q)) * (I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2)⁻¹) ^ 2 =
      -(b ^ 2 + -1 * 4 * a * c) * P.pow v (q * 2⁻¹ + -1 * 1 + 1) ^ 2 * P.pow v (n + -1 * q) ^ 2 * (I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2 ^ 2)⁻¹ := by
    generalize I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2 = R at sq r0 ⊢
    rw [e3, e2, e1] at sq
    generalize P.pow v (n + -1 * q) = W at sq ⊢
    generalize P.pow v (q * 2⁻¹ + -1 * 1 + 1) = X at sq ⊢
    field_simp
    linear_combination 4 * a * sq
  have k1 : -(b ^ 2 + -1 * 4 * a * c) * P.pow v (q * 2⁻¹ + -1 * 1 + 1) ^ 2 * P.pow v (n + -1 * q) ^ 2 * (I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2 ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 D0) (pow_ne_zero 2 X0)) (pow_ne_zero 2 W0)) (inv_ne_zero (pow_ne_zero 2 r0))
  have k2 : P.pow v (q * 2⁻¹ + -1 * 1 + 1) * P.pow v (n + -1 * q) ^ 2 * (b ^ 2 + -1 * 4 * a * c) * (n + -1 * q) * 2⁻¹ * P.pow v (q * 2⁻¹ + -1 * 1 + 1) ^ 2 * v⁻¹ * (I.root (a * P.pow v q + b * P.pow v n + c * P.pow v (2 * n + -1 * q)) 2 ^ 3)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X0 (pow_ne_zero 2 W0)) D0) n0)
      (by norm_num)) (pow_ne_zero 2 X0)) (inv_ne_zero v0)) (inv_ne_zero (pow_ne_zero 3 r0))
  rw [e, e0]
  refine ⟨⟨⟨⟨hX, .inr hW⟩, ⟨⟨⟨h1, h2⟩, h3⟩, r⟩, r0⟩, hd, k2⟩, ⟨n0, rfl⟩, k1, ?_⟩
  generalize n + -1 * q = N at W0 n0 ⊢
  generalize b ^ 2 + -1 * 4 * a * c = Δ at D0 ⊢
  generalize P.pow v N = W at W0 ⊢
  generalize P.pow v (q * 2⁻¹ + -1 * 1 + 1) = X at X0 ⊢
  field_simp

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_subst Laws.real (.real _) NearLaws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_subst Laws.complex (.complex _) NearLaws.complex

end OSR.Rubi.S1_2_4_2
