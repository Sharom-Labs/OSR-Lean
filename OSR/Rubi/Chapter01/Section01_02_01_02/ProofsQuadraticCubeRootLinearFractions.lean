module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To088AndUnreleasedRules129To137AndVersion4_16Rules001To128
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Toolkit

/-- When the coefficient relation holds, the scaled cube root lies on the Fermat cubic
`R³ = (B - z)³ + z³`; the resulting ratio reduces the antiderivative to `1/(1-y³)`. -/
private theorem quadratic_cube_root_linear_fraction {a b c d e t : ℝ}
    (hc : c ≠ 0) (he : e ≠ 0) (hB : 2 * c * d - b * e ≠ 0)
    (hcoef : c ^ 2 * d ^ 2 - b * c * d * e + b ^ 2 * e ^ 2 - 3 * a * c * e ^ 2 = 0)
    (hq : 0 < a + b * t + c * t ^ 2) (hl : d + e * t ≠ 0) :
    let B := 2 * c * d - b * e
    let K₀ := 3 * c * e ^ 2 * B
    let K := K₀ * ((K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
    let S (x : ℝ) := (a + b * x + c * x ^ 2) ^ (1 * 3⁻¹ : ℝ)
    let Y (x : ℝ) := (B - c * (d + e * x)) * (K * S x)⁻¹
    K ≠ 0 ∧ K * S t ≠ 0 ∧ 1 - Y t ^ 3 ≠ 0 ∧
      ∃ dy, HasDerivAt Y dy t ∧ dy / (1 - Y t ^ 3) = -(K ^ 2 / (3 * c * e)) / ((d + e * t) * S t) := by
  dsimp only
  let B := 2 * c * d - b * e
  let K₀ := 3 * c * e ^ 2 * B
  let K := K₀ * ((K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let Q (x : ℝ) := a + b * x + c * x ^ 2
  let S (x : ℝ) := Q x ^ (1 * 3⁻¹ : ℝ)
  let z (x : ℝ) := c * (d + e * x)
  let N (x : ℝ) := B - z x
  let R (x : ℝ) := K * S x
  have hK₀ : K₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 he)) hB
  obtain ⟨hk3, _, _, hkpos, _⟩ := rpow_thirds (sq_pos_of_ne_zero hK₀)
  have hk : K ≠ 0 := mul_ne_zero hK₀ (inv_ne_zero hkpos.ne')
  have hK3 : K ^ 3 = K₀ := by
    dsimp only [K]
    rw [mul_pow, inv_pow, hk3]
    field_simp
  obtain ⟨hs3, _, _, hspos, _⟩ := rpow_thirds hq
  have hs : S t ≠ 0 := hspos.ne'
  have hr : R t ≠ 0 := mul_ne_zero hk hs
  have hz : z t ≠ 0 := mul_ne_zero hc hl
  have hsQ : S t ^ 3 = Q t := hs3
  have hBz (x : ℝ) : N x + z x = B := by dsimp [N]; ring
  have hf : R t ^ 3 = N t ^ 3 + z t ^ 3 := by
    change (K * S t) ^ 3 = _
    rw [mul_pow, hK3, hsQ]
    dsimp [K₀, B, Q, N, z]
    linear_combination -(2 * c * d - b * e) * hcoef
  have dz : HasDerivAt z (c * e) t := by
    convert (((hasDerivAt_id' t).const_mul e).const_add d).const_mul c using 1; simp
  have dn : HasDerivAt N (-(c * e)) t := dz.const_sub B
  have dq : HasDerivAt Q (b + 2 * c * t) t := by
    convert ((((hasDerivAt_id' t).const_mul b).const_add a).add
      (((hasDerivAt_id' t).pow 2).const_mul c)) using 1; simp; ring
  have dr : HasDerivAt R (c * e * (z t ^ 2 - N t ^ 2) / R t ^ 2) t := by
    refine ((dq.rpow_const (p := 1 * 3⁻¹) (.inl hq.ne')).const_mul K).congr_deriv ?_
    have hqt : Q t ≠ 0 := hq.ne'
    rw [Real.rpow_sub_one hqt]
    change K * ((b + 2 * c * t) * (1 * 3⁻¹) * (S t / Q t)) = _
    rw [← hsQ, show R t = K * S t from rfl]
    have hK3' : K ^ 3 = 3 * c * e ^ 2 * B := hK3
    generalize K = k at hk hK3' ⊢
    generalize S t = s at hs ⊢
    field_simp [hs, hk]
    dsimp [B, N, z] at hK3' ⊢
    linear_combination (b + 2 * c * t) * hK3'
  let y := N t * (R t)⁻¹
  have hfY : 1 - y ^ 3 = z t ^ 3 / R t ^ 3 := by
    dsimp only [y]
    rw [mul_pow, inv_pow]
    field_simp
    linear_combination hf
  have dy : HasDerivAt (fun x => N x * (R x)⁻¹) (-(c * e * B * z t ^ 2) / R t ^ 4) t := by
    refine (dn.mul (dr.inv hr)).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp [hr]
    linear_combination -hf - z t ^ 2 * hBz t
  refine ⟨hk, hr, ?_, _, dy, ?_⟩
  · change 1 - y ^ 3 ≠ 0
    rw [hfY]
    exact div_ne_zero (pow_ne_zero 3 hz) (pow_ne_zero 3 hr)
  · change (-(c * e * B * z t ^ 2) / R t ^ 4) / (1 - y ^ 3) =
      -(K ^ 2 / (3 * c * e)) / ((d + e * t) * S t)
    rw [hfY]
    have hL : z t = c * (d + e * t) := rfl
    rw [hL, show R t = K * S t from rfl]
    have hK3' : K ^ 3 = 3 * c * e ^ 2 * B := hK3
    generalize K = k at hk hK3' ⊢
    generalize S t = s at hs ⊢
    generalize d + e * t = l at hl ⊢
    field_simp [hc, he, hk, hs, hl]
    linear_combination hK3'

end OSR.Toolkit

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "Eᵛ" => Expr.var
local notation "Eᵢ" => Expr.int
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:65 " -ₑ " => Expr.app2 BinaryOperation.sub
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixr:80 " ^ₑ " => Expr.pow
local notation "invₑ(" x ")" => Expr.pow x (Expr.int (-1))
local notation "thirdₑ" => (Eᵢ 1 *ₑ invₑ(Eᵢ 3))

def linearQuadraticCubeRootPrimitive : Expr :=
  let a := Eᵛ "a"; let b := Eᵛ "b"; let c := Eᵛ "c"; let d := Eᵛ "d"; let e := Eᵛ "e"; let x := Eᵛ "x"
  let B := Eᵢ 2 *ₑ c *ₑ d -ₑ b *ₑ e
  let K₀ := Eᵢ 3 *ₑ c *ₑ (e ^ₑ Eᵢ 2) *ₑ B
  let K := K₀ *ₑ invₑ((K₀ ^ₑ Eᵢ 2) ^ₑ thirdₑ)
  let S := (a +ₑ b *ₑ x +ₑ c *ₑ (x ^ₑ Eᵢ 2)) ^ₑ thirdₑ
  let y := (B -ₑ c *ₑ (d +ₑ e *ₑ x)) *ₑ invₑ(K *ₑ S)
  let s := Expr.app2 .root (Eᵢ 3) (Eᵢ 2)
  let logAbs (z : Expr) := Expr.app1 .ln (.app1 .abs z)
  (Eᵢ (-3) *ₑ c *ₑ e *ₑ invₑ(K ^ₑ Eᵢ 2)) *ₑ
    (invₑ(s) *ₑ Expr.app1 .arctan ((Eᵢ 1 +ₑ Eᵢ 2 *ₑ y) *ₑ invₑ(s)) +ₑ
      (invₑ(Eᵢ 6) *ₑ logAbs (Eᵢ 1 -ₑ y ^ₑ Eᵢ 3) -ₑ invₑ(Eᵢ 2) *ₑ logAbs (Eᵢ 1 -ₑ y)))

set_option maxHeartbeats 600000 in
private theorem linearQuadraticCubeRootPrimitive_holds (E : HeadInterpretation ℝ) (cs : List Condition)
    (coefficients : ∀ env : String → ℝ,
      (AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env cs) →
      let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
      c ^ 2 * d ^ 2 - b * c * d * e + b ^ 2 * e ^ 2 - 3 * a * c * e ^ 2 = 0 ∧
        c ≠ 0 ∧ e ≠ 0 ∧ 2 * c * d - b * e ≠ 0) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.body linearQuadraticCubeRootPrimitive := by
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hcs t hF => ?_
  have hc := coefficients env hcs
  simp only [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, linearQuadraticCubeRootPrimitive] at hF ⊢
  read_rule at hF ⊢
  dsimp only at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real,
    realWithHeads_pow_eq, one_third_int_or_iff, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation] at hF ⊢
  obtain ⟨hcoef', hc, he, hb⟩ := hc
  let B := 2 * c * d - b * e
  let K₀ := 3 * c * e ^ 2 * B
  let K := K₀ * ((K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let S (x : ℝ) := (a + b * x + c * x ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have hn (v : ℝ) := quadratic_cube_root_linear_fraction (t := v) hc he hb hcoef'
  have H : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 ∧ d + e * v ≠ 0 := hF.mono fun v h =>
    ⟨(real_with_heads_pow_defined_thirds E _).1.1 h.1, left_ne_zero_of_mul h.2⟩
  obtain ⟨hp, hl⟩ := H.self_of_nhds
  obtain ⟨hk, _, hy, dy, dY, hdy⟩ := hn t hp hl
  have dF := (((cubic_binomial_normalized_slopes hy).2.1).comp t dY).const_mul (-3 * c * e * (K ^ 2)⁻¹)
  rw [one_div, ← div_eq_inv_mul, hdy] at dF
  refine ⟨_, _, dF, ?_, ?_⟩
  · change 1 * ((d + e * t) * S t)⁻¹ =
      (-3 * c * e * (K ^ 2)⁻¹) * (-(K ^ 2 / (3 * c * e)) / ((d + e * t) * S t))
    have hs : S t ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    change K ≠ 0 at hk
    generalize K = W at hk ⊢
    generalize S t = U at hs ⊢
    field_simp [hc, he, hk, hl, hs]
  · filter_upwards [H] with v ⟨hp, hl⟩
    obtain ⟨hk, hks, hy, _, _, _⟩ := hn v hp hl
    have hy' := (cubic_binomial_normalized_slopes hy).1
    have hK₀ : K₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 he)) hb
    have hKpos : 0 < (K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ) := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hK₀) _
    have hKdef : (PowerExtension.realWithHeads E).powDefined (K₀ ^ 2) (1 * 3⁻¹) := .inl (sq_pos_of_ne_zero hK₀)
    have hSdef : (PowerExtension.realWithHeads E).powDefined (a + b * v + c * v ^ 2) (1 * 3⁻¹) := .inl hp
    have ar (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctan z = Real.arctan z := rfl
    have ad (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctanDefined z := trivial
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | exact hKdef | exact hSdef | exact hKpos.ne' | exact pow_ne_zero 2 hk | exact hks | exact hy | exact hy' | exact ad _ | trivial | positivity
    · simp only [ar, Function.comp_apply, K, K₀, B, sub_eq_add_neg, neg_mul]

/-- Use a signed cube-root scale and absolute logarithms. -/
def rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm : CalculusRule := { rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AbsoluteValueForm"
  result := linearQuadraticCubeRootPrimitive }

def rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a=1/3`, `b=c=d=e=1`, at `x=0`. -/
theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine linearQuadraticCubeRootPrimitive_holds E _ fun env hcs => ?_
  simp only [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm, rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm] at hcs
  read_rule at hcs
  simp only [neg_one_mul] at hcs
  obtain ⟨hcoef, hsign, he, _, _, hc⟩ := hcs
  refine ⟨?_, hc, he, ?_⟩
  · linear_combination hcoef
  · change 0 < env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -env "b" * env "e") at hsign
    simpa only [sub_eq_add_neg, neg_mul] using right_ne_zero_of_mul hsign.ne'

/-- Use a signed cube-root scale and absolute logarithms. -/
def rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm : CalculusRule := { rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AbsoluteValueForm"
  result := linearQuadraticCubeRootPrimitive }

def rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a=1/3`, `b=c=1`, `d=e=-1`, at `x=0`. -/
theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine linearQuadraticCubeRootPrimitive_holds E _ fun env hcs => ?_
  simp only [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm, rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm] at hcs
  read_rule at hcs
  simp only [neg_one_mul] at hcs
  obtain ⟨hcoef, hsign, he, _, _, hc⟩ := hcs
  refine ⟨?_, hc, he, ?_⟩
  · linear_combination hcoef
  · change env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -env "b" * env "e") < 0 at hsign
    simpa only [sub_eq_add_neg, neg_mul] using right_ne_zero_of_mul hsign.ne

/-- Use a signed cube-root scale and absolute logarithms. -/
def rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm : CalculusRule := { rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AbsoluteValueForm"
  result := linearQuadraticCubeRootPrimitive }

def rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a=1/3`, `b=c=d=e=1`, at `x=0`. -/
theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine linearQuadraticCubeRootPrimitive_holds E _ fun env hcs => ?_
  simp only [rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm, rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm] at hcs
  read_rule at hcs
  simp only [neg_one_mul] at hcs
  obtain ⟨hB, hcoef, _, he, _, _, hc⟩ := hcs
  refine ⟨?_, hc, he, ?_⟩
  · linear_combination hcoef
  · simpa only [sub_eq_add_neg, neg_mul] using hB

/-- Use a signed cube-root scale and absolute logarithms. -/
def rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm : CalculusRule := { rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AbsoluteValueForm"
  result := linearQuadraticCubeRootPrimitive }

def rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a=1/3`, `b=c=d=e=1`, at `x=0`. -/
theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine linearQuadraticCubeRootPrimitive_holds E _ fun env hcs => ?_
  simp only [rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAbsoluteValueForm, rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm] at hcs
  read_rule at hcs
  simp only [neg_one_mul] at hcs
  obtain ⟨hB, hcoef, _, he, _, _, hc⟩ := hcs
  refine ⟨?_, hc, he, ?_⟩
  · linear_combination hcoef
  · simpa only [sub_eq_add_neg, neg_mul] using hB

end OSR.Rubi
