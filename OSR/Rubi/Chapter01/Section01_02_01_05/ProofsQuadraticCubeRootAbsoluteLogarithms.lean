module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_02_01_05.Lemmas.QuadraticCubeRootArctanLog
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Insert absolute values inside logarithms in these closed-form results. -/
def quadraticCubeRootAbsoluteLogArguments : Expr → Expr
  | .app1 .ln a => .app1 .ln (.app1 .abs a)
  | .app2 o a b => .app2 o (quadraticCubeRootAbsoluteLogArguments a) (quadraticCubeRootAbsoluteLogArguments b)
  | .pow a b => .pow (quadraticCubeRootAbsoluteLogArguments a) (quadraticCubeRootAbsoluteLogArguments b)
  | a => a

/-- Use absolute values inside the logarithms; the cube roots are unchanged. -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms : CalculusRule :=
  { rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
    id := "integration.rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms"
    result := quadraticCubeRootAbsoluteLogArguments rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result }

/-- No additional semantic heads. -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms.heads : List HeadSemantics := []

/-- Instance: `a=h=1`, `c=f=-1`, `d=-3`, `g=3`, at `x=0`. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms.heads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms .real := by
  refine ⟨by simp [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, quadraticCubeRootAbsoluteLogArguments] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, ar, ad,
    realWithHeads_lt, rootTwo, true_and, and_true, ln_abs_real, ln_defined_abs_real, abs_defined_real] at hc hF ⊢
  obtain ⟨hcd, hcg, a0, g0, h0, c0, d0, f0⟩ := hc
  let k := 3 * h * g⁻¹
  let U (v : ℝ) := k * v
  let J := d * 3⁻¹
  let A := a ^ (1 * 3⁻¹ : ℝ)
  let B : ℝ := 2 ^ (1 * 3⁻¹ : ℝ)
  let D : ℝ := √3
  let R (w : ℝ) := (1 - w) ^ (1 * 3⁻¹ : ℝ)
  let S (w : ℝ) := (1 + w) ^ (1 * 3⁻¹ : ℝ)
  have B0 : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have A0 : 0 < A := Real.rpow_pos_of_pos a0 _
  have D0 : D ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hD := (L.root_of_pos 3 (by change (0 : ℝ) < 3; norm_num)).1
  have J0 : J ≠ 0 := mul_ne_zero d0 (by norm_num)
  have k0 : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) (inv_ne_zero g0)
  have kg : k * g = 3 * h := by dsimp only [k]; field_simp
  have ka : c = -a * k ^ 2 := by
    dsimp only [k]
    field_simp
    linear_combination hcg
  have kf : f = J * k ^ 2 := by
    apply (mul_left_cancel₀ a0.ne')
    rw [ka] at hcd
    dsimp only [J]
    linear_combination hcd / 3
  have hQ (v : ℝ) : a + c * v ^ 2 = a * ((1 - U v) * (1 + U v)) := by rw [ka]; dsimp only [U]; ring
  have hJ (v : ℝ) : d + f * v ^ 2 = J * (3 + U v ^ 2) := by rw [kf]; dsimp only [U, J]; ring
  have hG (v : ℝ) : g + h * v = g * 3⁻¹ * (3 + U v) := by dsimp only [U]; linear_combination -(v / 3) * kg
  have hdom : ∀ᶠ v in 𝓝 t, 0 < 1 - U v ∧ 0 < 1 + U v := hF.mono fun v hv => by
    rw [hQ] at hv
    have hp := pos_of_mul_pos_right hv.1 a0.le
    rcases mul_pos_iff.mp hp with hd | hd
    · exact hd
    · exfalso; linarith [hd.1, hd.2]
  obtain ⟨hu, hv⟩ := hdom.self_of_nhds
  have rb2 : (2 : ℝ) ^ (2 * 3⁻¹ : ℝ) = B ^ 2 := (rpow_thirds (by norm_num : (0 : ℝ) < 2)).2.1
  have rb5 : (2 : ℝ) ^ (5 * 3⁻¹ : ℝ) = 2 * B ^ 2 := by
    rw [show (5 * 3⁻¹ : ℝ) = 1 + 2 * 3⁻¹ by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, rb2]
  have db5 : (PowerExtension.realWithHeads E).powDefined 2 (5 * 3⁻¹) := .inl (by norm_num)
  have dU : HasDerivAt U k t := by simpa [U] using (hasDerivAt_id' t).const_mul k
  let κ := h * (B ^ 2 * A * f)⁻¹
  have dprim := (((hasDerivAt_real_quadratic_cube_root_arctan_log E hu hv J0).comp t dU).const_mul κ)
  refine ⟨_, _, dprim, ?_, ?_⟩
  · have rS : (a + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = A * (R (U t) * S (U t)) := by
      rw [hQ, Real.mul_rpow a0.le (mul_pos hu hv).le, Real.mul_rpow hu.le hv.le]
    rw [hJ, hG, rS]
    have r0 : R (U t) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have s0 : S (U t) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
    have q0 : 3 + U t ^ 2 ≠ 0 := by positivity
    change g * 3⁻¹ * (3 + U t) * (A * (R (U t) * S (U t)) * (J * (3 + U t ^ 2)))⁻¹ =
      κ * (B ^ 2 * (3 + U t) * (R (U t) * S (U t) * (3 + U t ^ 2))⁻¹ * k)
    dsimp only [κ]
    field_simp [B0.ne', A0.ne', f0, J0, r0, s0, q0]
    linear_combination (3 + U t) * g * kf + (3 + U t) * J * k * kg
  · filter_upwards [hdom] with v ⟨hu, hv⟩
    have e1 : 1 + -1 * 3 * h * v * g⁻¹ = 1 - U v := by dsimp only [U,k]; ring
    have e2 : 1 + 3 * h * v * g⁻¹ = 1 + U v := by dsimp only [U,k]; ring
    have rU := (rpow_thirds hu).2.1
    have rs : 0 < S (U v) := Real.rpow_pos_of_pos hv _
    have rJ : d + f * v ^ 2 ≠ 0 := by rw [hJ]; exact mul_ne_zero J0 (by positivity)
    simp only [e1, e2, rb2, rb5, rU, hD, db5, rJ, or_true, true_and, and_true, g0, a0, hu, hv, D0, not_false_eq_true, one_mul, neg_one_mul]
    have e1' : 1 + -3 * h * v * g⁻¹ = 1 - U v := by rw [← e1]; ring
    simp only [e1', rU, hu, rJ, true_and, and_true]
    have s0v : (1 + U v) ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
    have A0' : a ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos a0 _).ne'
    have W0 : ((1 - U v) ^ (1 * 3⁻¹ : ℝ)) ^ 2 + 2 ^ (3⁻¹ : ℝ) * (1 + U v) ^ (3⁻¹ : ℝ) ≠ 0 := by
      have b : 0 < (2 : ℝ) ^ (3⁻¹ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have s : 0 < (1 + U v) ^ (3⁻¹ : ℝ) := Real.rpow_pos_of_pos hv _
      positivity
    have dn : √(3 : ℝ) ≠ 0 := D0
    have bn : (2 : ℝ) ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    simp only [one_mul] at W0
    change ((2 : ℝ) ^ (3⁻¹ : ℝ)) ≠ 0 at bn
    constructor
    · dsimp only [B, one_mul]
      simp [dn, bn, A0', s0v, W0, f0, rJ, show (0 : ℝ) < 2 by norm_num]
    · rw [hJ]
      dsimp only [κ, A, B, one_mul, Function.comp_apply]
      field_simp [A0', f0, bn]
      ring

/-- Use absolute values inside the logarithms; the cube roots are unchanged. -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms : CalculusRule :=
  { rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm with
    id := "integration.rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms"
    result := quadraticCubeRootAbsoluteLogArguments rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result }

/-- No additional semantic heads. -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms.heads : List HeadSemantics := []

/-- Instance: `a=0`, `b=e=g=2`, `c=f=-1`, `d=-4`, `h=1`, at `x=1`. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms.heads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms .real := by
  refine ⟨by simp [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, quadraticCubeRootAbsoluteLogArguments] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, ar, ad,
    realWithHeads_lt, rootTwo, true_and, and_true, ln_abs_real, ln_defined_abs_real, abs_defined_real] at hc hF ⊢
  obtain ⟨hce, hcd, hcg, ⟨T20, hK⟩, h0, b0, c0, e0, f0⟩ := hc
  let T := 2 * c * g + -1 * b * h
  let K := -9 * c * h ^ 2 * (T ^ 2)⁻¹
  let M := a - b ^ 2 * (4 * c)⁻¹
  let l := 3 * h * T⁻¹
  let k := 2 * c * l
  let U (v : ℝ) := l * (b + 2 * c * v)
  let J := -(f * M * c⁻¹)
  let A := M ^ (1 * 3⁻¹ : ℝ)
  let B : ℝ := 2 ^ (1 * 3⁻¹ : ℝ)
  let C := K ^ (1 * 3⁻¹ : ℝ)
  let R (w : ℝ) := (1 - w) ^ (1 * 3⁻¹ : ℝ)
  let S (w : ℝ) := (1 + w) ^ (1 * 3⁻¹ : ℝ)
  have T0 : T ≠ 0 := fun ht => T20 (by change T ^ 2 = 0; rw [ht]; norm_num)
  have Kpos : 0 < K := hK
  have hT : T ^ 2 = 9 * h ^ 2 * (b ^ 2 - 4 * a * c) := by
    dsimp only [T]
    linear_combination 4 * hcg
  have hMK : M * K = 4⁻¹ := by
    dsimp only [M, K]
    field_simp [c0, T0]
    linear_combination -hT
  have Mpos : 0 < M := by
    apply pos_of_mul_pos_right _ Kpos.le
    rw [mul_comm K M, hMK]; norm_num
  have hMl : M * l ^ 2 = -(4 * c)⁻¹ := by
    dsimp only [l, K] at hMK ⊢
    field_simp [c0, T0] at hMK ⊢
    linear_combination -hMK
  have hJ (v : ℝ) : d + e * v + f * v ^ 2 = J * (3 + U v ^ 2) := by
    have eil : e * c = b * f := by linear_combination hce
    have JD : J * l ^ 2 = f * (4 * c ^ 2)⁻¹ := by
      dsimp only [J]
      calc
        _ = -f * (M * l ^ 2) * c⁻¹ := by ring
        _ = _ := by rw [hMl]; field_simp [c0]
    dsimp only [U]
    rw [mul_pow, show J * (3 + l ^ 2 * (b + 2 * c * v) ^ 2) = 3 * J + (J * l ^ 2) * (b + 2 * c * v) ^ 2 by ring, JD]
    dsimp only [J, M]
    field_simp [c0]
    linear_combination 4 * hcd + 4 * c * v * eil
  have hQ (v : ℝ) : a + b * v + c * v ^ 2 = M * ((1 - U v) * (1 + U v)) := by
    rw [show (1 - U v) * (1 + U v) = 1 - U v ^ 2 by ring]
    dsimp only [U]
    rw [mul_pow, mul_sub, mul_one, ← mul_assoc, hMl]
    dsimp only [M]
    field_simp [c0]
    ring
  have gU (v : ℝ) : (g + h * v) * k = h * (3 + U v) := by
    dsimp only [k, l, U]
    field_simp [T0]
    dsimp only [T]
    ring
  have fk : J * k ^ 2 = f := by
    dsimp only [J, k]
    calc
      _ = -(f * c⁻¹ * (2 * c) ^ 2) * (M * l ^ 2) := by ring
      _ = _ := by rw [hMl]; field_simp [c0]; norm_num
  have k0 : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (mul_ne_zero (mul_ne_zero (by norm_num) h0) (inv_ne_zero T0))
  have J0 : J ≠ 0 := fun j => f0 (by rw [← fk, j, zero_mul])
  have hD := (L.root_of_pos 3 (by change (0 : ℝ) < 3; norm_num)).1
  have D0 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have dU : HasDerivAt U k t := by
    have d := ((((hasDerivAt_id' t).const_mul (2 * c)).const_add b).const_mul l)
    simpa [U, k, mul_comm] using d
  have hdom : ∀ᶠ v in 𝓝 t, 0 < 1 - U v ∧ 0 < 1 + U v := hF.mono fun v hv => by
    rw [hQ] at hv
    have hp := pos_of_mul_pos_right hv.1 Mpos.le
    rcases mul_pos_iff.mp hp with h | h
    · exact h
    · exfalso; linarith [h.1, h.2]
  obtain ⟨hu, hv⟩ := hdom.self_of_nhds
  obtain ⟨B3, rb2, B0, -⟩ := rpow_thirds (by norm_num : (0 : ℝ) < 2)
  have C0 : 0 < C := Real.rpow_pos_of_pos Kpos _
  have A0 : 0 < A := Real.rpow_pos_of_pos Mpos _
  have BA : C * B ^ 2 * A = 1 := by
    have hC := (rpow_thirds Kpos).1
    have hA := (rpow_thirds Mpos).1
    have h : (C * B ^ 2 * A) ^ 3 = (1 : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, show (B ^ 2) ^ 3 = (B ^ 3) ^ 2 by ring]
      change (K ^ (1 * 3⁻¹ : ℝ)) ^ 3 * ((2 ^ (1 * 3⁻¹ : ℝ)) ^ 3) ^ 2 * (M ^ (1 * 3⁻¹ : ℝ)) ^ 3 = _
      rw [hC, B3, hA]
      linear_combination 4 * hMK
    exact (pow_left_inj₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).1 h
  let κ := h * C * f⁻¹
  have dprim := (((hasDerivAt_real_quadratic_cube_root_arctan_log E hu hv J0).comp t dU).const_mul κ)
  refine ⟨_, _, dprim, ?_, ?_⟩
  · have rS : (a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = A * (R (U t) * S (U t)) := by
      rw [hQ, Real.mul_rpow Mpos.le (mul_pos hu hv).le, Real.mul_rpow hu.le hv.le]
    rw [hJ, rS]
    have r0 : R (U t) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have s0 : S (U t) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
    have q0 : 3 + U t ^ 2 ≠ 0 := by positivity
    change (g + h * t) * (A * (R (U t) * S (U t)) * (J * (3 + U t ^ 2)))⁻¹ =
      κ * (B ^ 2 * (3 + U t) * (R (U t) * S (U t) * (3 + U t ^ 2))⁻¹ * k)
    dsimp only [κ]
    field_simp [A0.ne', f0, J0, r0, s0, q0]
    rw [← fk]
    linear_combination J * k * gU t - (h * (3 + U t) * k * J) * BA
  · filter_upwards [hdom] with v ⟨hu, hv⟩
    have e1 : 1 + -1 * 3 * h * (b + 2 * c * v) * T⁻¹ = 1 - U v := by dsimp only [U,l]; ring
    have e1' : 1 + -3 * h * (b + 2 * c * v) * T⁻¹ = 1 - U v := by rw [← e1]; ring
    have e2 : 1 + 3 * h * (b + 2 * c * v) * T⁻¹ = 1 + U v := by dsimp only [U,l]; ring
    have rU := (rpow_thirds hu).2.1
    have rJ : d + e * v + f * v ^ 2 ≠ 0 := by rw [hJ]; exact mul_ne_zero J0 (by positivity)
    have s0v : (1 + U v) ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
    have W0 : ((1 - U v) ^ (3⁻¹ : ℝ)) ^ 2 + 2 ^ (3⁻¹ : ℝ) * (1 + U v) ^ (3⁻¹ : ℝ) ≠ 0 := by
      have b : 0 < (2 : ℝ) ^ (3⁻¹ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have s : 0 < (1 + U v) ^ (3⁻¹ : ℝ) := Real.rpow_pos_of_pos hv _
      positivity
    simp only [← show T = 2 * c * g + -1 * b * h by rfl, ← show K = -9 * c * h ^ 2 * (T ^ 2)⁻¹ by rfl]
    simp only [e1, e1', e2, rb2, rU, hD, rJ, or_true, true_and, and_true, T0, T20, Kpos, hu, hv, D0, not_false_eq_true, one_mul, neg_one_mul]
    constructor
    · simp [D0, T0, f0, s0v, W0, rJ, show (0 : ℝ) < 2 by norm_num]
    · rw [hJ]
      dsimp only [κ, C, B, one_mul, Function.comp_apply]
      field_simp [f0]
      ring

/-- This rule uses no additional semantic heads. -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- This rule uses no additional semantic heads. -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.heads : List HeadSemantics := []

private def quadraticCubeRootSample021 : String → ℝ := fun | "a" => 1 | "c" => -1 | "d" => -3 | "f" => -1 | "g" => 3 | "h" => 1 | _ => 0

private theorem quadraticCubeRootSample021_source (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P quadraticCubeRootSample021 c) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update quadraticCubeRootSample021 "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body) ∧
      evalWithPowers I P (Function.update quadraticCubeRootSample021 "x" 0) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body ≠ 0 := by
  let env := quadraticCubeRootSample021
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  have p3 : P.pow 3 (-1) = 3⁻¹ := by
    simpa using L.pow.pow_int (3 : ℝ) (-1)
  have p2 (x : ℝ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
  have hc : ∀ c ∈ rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, quadraticCubeRootSample021, p2, L.pow_neg_one_defined, p3, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  have hU : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 - x ^ 2 := by
    have hc : ContinuousAt (fun x : ℝ => 1 - x ^ 2) 0 := by fun_prop
    exact continuousAt_const.eventually_lt hc (by norm_num)
  have hV : ∀ᶠ x in 𝓝 (0 : ℝ), -3 - x ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℝ => -3 - x ^ 2) 0 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    have d : P.powDefined (1 - x ^ 2) (1 * 3⁻¹) := (real_with_heads_pow_defined_thirds E _).1.mpr hu
    simp only [L.pow_two_defined, L.pow_neg_one_defined, p3, p2, env, quadraticCubeRootSample021, true_and, and_true]
    have ea : (1 + -1 * x ^ 2 : ℝ) = 1 - x ^ 2 := by ring
    have eb : (-3 + -1 * x ^ 2 : ℝ) = -3 - x ^ 2 := by ring
    rw [ea, eb]
    have l2 := (L.pow_two_defined x).mpr trivial
    have l3 : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    exact ⟨⟨⟨l2, l3, .inr d⟩, l2⟩, (L.pow_neg_one_defined _).mpr (mul_ne_zero (L.alg.ne_zero _ _ d) hv)⟩

  refine ⟨hc, hF, ?_⟩
  simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
  read_rule
  norm_num [env, quadraticCubeRootSample021, p3, p2, PowerExtension.realWithHeads, Real.rpow_neg_one]

/-- The example for #21 meets the coefficient conditions and has a nonzero integrand at `x = 0`. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms_applies_real :
    let r := rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ),
      let I := FieldInterpretation.real.withHeadInterpretation E
      let P := PowerExtension.realWithHeads E
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
        (∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
        evalWithPowers I P (Function.update env "x" 0) r.body ≠ 0 :=
  ⟨HeadInterpretation.none, quadraticCubeRootSample021, quadraticCubeRootSample021_source _⟩

/-- At `x = 0`, with `a = 1`, `c = -1`, `d = -3`, `f = -1`, `g = 3`, `h = 1`, the source
is defined near the point, but the first logarithm's argument is `-3`. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.heads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have ⟨hc, hF, _⟩ := quadraticCubeRootSample021_source E
  have L := InterpretationLaws.realWithHeads E
  have bad := (h.2 E hE quadraticCubeRootSample021 hc 0 hF).1.self_of_nhds
  simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at bad
  read_rule at bad
  have cut : ¬ (FieldInterpretation.real.withHeadInterpretation E).lnDefined (-3) := by
    change ¬ (0 : ℝ) < -3
    norm_num
  exact cut (by simpa [quadraticCubeRootSample021, L.pow.pow_ofNat] using bad.1.2.1.2)

private def quadraticCubeRootSample053 : String → ℝ := fun | "a" => 0 | "b" => 2 | "c" => -1 | "d" => -4 | "e" => 2 | "f" => -1 | "g" => 2 | "h" => 1 | _ => 0

private theorem quadraticCubeRootSample053_source (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.conditions, ConditionHoldsWithPowers I P quadraticCubeRootSample053 c) ∧
      (∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update quadraticCubeRootSample053 "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.body) ∧
      evalWithPowers I P (Function.update quadraticCubeRootSample053 "x" 1) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.body ≠ 0 := by
  let env := quadraticCubeRootSample053
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  have p3 : P.pow 3 (-1) = 3⁻¹ := by
    simpa using L.pow.pow_int (3 : ℝ) (-1)
  have p2 (x : ℝ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
  have p36 : (PowerExtension.realWithHeads E).pow 36 (-1) = (36 : ℝ)⁻¹ := by
    simpa using L.pow.pow_int (36 : ℝ) (-1)
  have hc : ∀ c ∈ rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, quadraticCubeRootSample053, p2, p36, L.pow_neg_one_defined, p3, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  have hU : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < 2 * x - x ^ 2 := by
    have hc : ContinuousAt (fun x : ℝ => 2 * x - x ^ 2) 1 := by fun_prop
    exact continuousAt_const.eventually_lt hc (by norm_num)
  have hV : ∀ᶠ x in 𝓝 (1 : ℝ), -4 + 2 * x - x ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℝ => -4 + 2 * x - x ^ 2) 1 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.body := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    have d : P.powDefined (2 * x - x ^ 2) (1 * 3⁻¹) := (real_with_heads_pow_defined_thirds E _).1.mpr hu
    simp only [L.pow_two_defined, L.pow_neg_one_defined, p3, p2, env, quadraticCubeRootSample053, true_and, and_true]
    have ea : (0 + 2 * x + -1 * x ^ 2 : ℝ) = 2 * x - x ^ 2 := by ring
    have eb : (-4 + 2 * x + -1 * x ^ 2 : ℝ) = -4 + 2 * x - x ^ 2 := by ring
    rw [ea, eb]
    have l2 := (L.pow_two_defined x).mpr trivial
    have l3 : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    exact ⟨⟨⟨l2, l3, .inr d⟩, l2⟩, (L.pow_neg_one_defined _).mpr (mul_ne_zero (L.alg.ne_zero _ _ d) hv)⟩

  refine ⟨hc, hF, ?_⟩
  simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
  read_rule
  norm_num [env, quadraticCubeRootSample053, p3, p2, PowerExtension.realWithHeads, Real.rpow_neg_one]

/-- The example for #53 meets the coefficient conditions and has a nonzero integrand at `x = 1`. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms_applies_real :
    let r := rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ),
      let I := FieldInterpretation.real.withHeadInterpretation E
      let P := PowerExtension.realWithHeads E
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
        (∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
        evalWithPowers I P (Function.update env "x" 1) r.body ≠ 0 :=
  ⟨HeadInterpretation.none, quadraticCubeRootSample053, quadraticCubeRootSample053_source _⟩

/-- At `x = 1`, with `a = 0`, `b = 2`, `c = -1`, `d = -4`, `e = 2`, `f = -1`, `g = 2`, `h = 1`, the source
is defined near the point, but the first logarithm's argument is `-3`. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_not_holds_real :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.heads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have ⟨hc, hF, _⟩ := quadraticCubeRootSample053_source E
  have L := InterpretationLaws.realWithHeads E
  have bad := (h.2 E hE quadraticCubeRootSample053 hc 1 hF).1.self_of_nhds
  simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm] at bad
  read_rule at bad
  have cut : ¬ (FieldInterpretation.real.withHeadInterpretation E).lnDefined (-3) := by
    change ¬ (0 : ℝ) < -3
    norm_num
  have hb := bad.1.2.1.2
  exact cut (by norm_num [quadraticCubeRootSample053, L.pow.pow_ofNat] at hb ⊢; exact hb)

end OSR.Rubi
