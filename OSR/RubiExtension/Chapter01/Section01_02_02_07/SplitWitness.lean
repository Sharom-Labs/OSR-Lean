module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitTerminal
import Mathlib.Tactic.Lemma

@[expose] public section

/-! # A split weighted example with an ordinary pole

Work input 39596, with `D = 3+t`, `T = 4-5t+t²` and `w = 2+3t+5t²`.
The reciprocal chart has three simple branch points and an ordinary
pole at zero; this tests the transfer all the way to the cubic heads.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial
open scoped BigOperators

noncomputable section

private def witnessWeight {K : Type} [Field K] (t : K) : K := 2+3*t+5*t^2

private def witnessNumerator {K : Type} [Field K] : Polynomial K :=
  C (-(2 : K)⁻¹) * (C 2*X^2 + C 3*X*(1-C 3*X) + C 5*(1-C 3*X)^2)

private lemma witness_eval_num {K : Type} [Field K] [CharZero K] (u : K) :
    (witnessNumerator : Polynomial K).eval u = -(2*u^2+3*u*(1-3*u)+5*(1-3*u)^2)/2 := by
  simp only [witnessNumerator, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_sub, eval_one,
    div_eq_mul_inv]
  ring

private theorem witness_cubic {K : Type} [NontriviallyNormedField K] [CharZero K] (u : K) :
    cubic 4 (-5) 1 3 1 u = -84*((u-1/7)*(u-1/4)*(u-1/3)) := by
  unfold cubic
  ring

private theorem witness_fraction {K : Type} [NontriviallyNormedField K] [CharZero K]
    {x : K} (hD : linear 3 1 (x ^ 2) ≠ 0) :
    let u := reciprocalCoordinate 3 1 x
    (witnessNumerator : Polynomial K).eval u / u^2 = sourceMultiplier 4 (-5) 1 3 1 witnessWeight 0 0 0 x := by
  intro u
  have hu : u ≠ 0 := inv_ne_zero hD
  have h : (1-3*u)/u = x^2 := by
    simpa only [one_mul, reciprocalCoordinate, u] using inverse_linear (d := 3) (t := x^2) (e := 1) one_ne_zero hD
  rw [witness_eval_num, sourceMultiplier, weight, zpow_zero, zpow_zero, zpow_zero, one_mul, mul_one,
    mul_one, mul_one, ← h]
  unfold witnessWeight
  field_simp

/-- A real source point on either side of the center uses the same
rational numerator and the source's own square-root sheet. -/
theorem real_split_weighted_witness {x : ℝ} (hx : x ≠ 0) (h : x^2 < 1) :
    let u := reciprocalCoordinate 3 1 x
    let Y := basedSheet FieldInterpretation.real (fun v => -84*((v-1/7)*(v-1/4)*(v-1/3))) u
      (reciprocalSheet FieldInterpretation.real 4 (-5) 1 3 1 x)
    ∃ (B : ℝ → ℝ) (A E : ℝ) (R : Fin 1 → ℝ),
      HasDerivAt (fun v => B (reciprocalCoordinate 3 1 v) * Y (reciprocalCoordinate 3 1 v) +
        realSplitCubicPrimitive (Finset.univ : Finset (Fin 1)) (fun _ => 0) R
          (1/7) (1/4) (1/3) (-84) u (Y u) A E (reciprocalCoordinate 3 1 v))
        ((2+3*x^2+5*x^4)/(Real.sqrt (3+x^2)*Real.sqrt (4-5*x^2+x^4))) x := by
  have hd : 0 < linear 3 1 (x ^ 2) := by unfold linear; positivity
  have ht : 0 < quadratic 4 (-5) 1 (x ^ 2) := by
    rw [show quadratic 4 (-5) 1 (x ^ 2) = (1-x^2)*(4-x^2) by unfold quadratic; ring]
    exact mul_pos (sub_pos.2 h) (sub_pos.2 (h.trans (by norm_num)))
  have hu : reciprocalCoordinate 3 1 x ≠ (0 : ℝ) := inv_ne_zero hd.ne'
  obtain ⟨B,A,E,R,hF⟩ := real_split_reciprocal_terminal (poles := Finset.univ)
    (ρ := fun _ : Fin 1 => 0) (a := 4) (b := -5) (c := 1) (d := 3) (e := 1)
    (r := 1/7) (s := 1/4) (t := 1/3) (q := -84) witnessWeight 0 0 0 one_ne_zero hx hd ht
    (by norm_num) (by norm_num) (by norm_num) witness_cubic
    (fun i _ j _ hne => (hne (Subsingleton.elim i j)).elim) (fun _ _ => hu)
    (fun _ => 2) witnessNumerator (by simpa using witness_fraction (x := x) hd.ne')
  have hrootD := InterpretationLaws.real.root_ne_zero
    (InterpretationLaws.real.root_of_pos (u := linear 3 1 (x ^ 2)) hd).1 hd.ne'
  have hrootT := InterpretationLaws.real.root_ne_zero
    (InterpretationLaws.real.root_of_pos (u := quadratic 4 (-5) 1 (x ^ 2)) ht).1 ht.ne'
  have hval : poweredSource PowerExtension.real 4 (-5) 1 3 1 witnessWeight 0 0 0 x =
      witnessWeight (x ^ 2) / (FieldInterpretation.real.root (linear 3 1 (x ^ 2)) 2 *
        FieldInterpretation.real.root (quadratic 4 (-5) 1 (x ^ 2)) 2) := by
    apply (eq_div_iff (mul_ne_zero hrootD hrootT)).mpr
    simpa only [poweredSource, weight, zpow_zero, mul_one, one_mul] using
      weighted_elliptic InterpretationLaws.real x (linear 3 1 (x ^ 2)) (quadratic 4 (-5) 1 (x ^ 2))
        witnessWeight 0 0 0 (Or.inl hd) (Or.inl ht)
  have hPolynomial : quadratic 4 (-5) 1 (x^2) = 4-5*x^2+x^4 := by unfold quadratic; ring
  have hWeight : witnessWeight (x^2) = 2+3*x^2+5*x^4 := by unfold witnessWeight; ring
  have hLinear : linear 3 1 (x^2) = 3+x^2 := by simp [linear]
  rw [hval, hPolynomial, hWeight, hLinear] at hF
  have hfilter : (Finset.univ : Finset (Fin 1)).filter (fun _ =>
       (0 : ℝ) ≠ 1/7 ∧ (0 : ℝ) ≠ 1/4 ∧ (0 : ℝ) ≠ 1/3) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _
    norm_num
  have hr (v : ℝ) : FieldInterpretation.real.root v 2 = Real.sqrt v := rfl
  dsimp only at hF
  simp only [hfilter, hr] at hF
  exact ⟨B,A,E,R,hF⟩

end
end OSR.RubiExtension.QuarticQuotients
