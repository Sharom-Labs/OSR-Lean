module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.QuadraticCubeRootLinearFractions
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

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

def linearQuadraticBinomialCubeRootPrimitive : Expr :=
  let a := Eᵛ "a"; let c := Eᵛ "b"; let d := Eᵛ "c"; let e := Eᵛ "d"; let x := Eᵛ "x"
  let B := Eᵢ 2 *ₑ c *ₑ d
  let K₀ := Eᵢ 3 *ₑ c *ₑ (e ^ₑ Eᵢ 2) *ₑ B
  let K := K₀ *ₑ invₑ((K₀ ^ₑ Eᵢ 2) ^ₑ thirdₑ)
  let S := (a +ₑ c *ₑ (x ^ₑ Eᵢ 2)) ^ₑ thirdₑ
  let y := (B -ₑ c *ₑ (d +ₑ e *ₑ x)) *ₑ invₑ(K *ₑ S)
  let s := Expr.app2 .root (Eᵢ 3) (Eᵢ 2)
  let logAbs (z : Expr) := Expr.app1 .ln (.app1 .abs z)
  (Eᵢ (-3) *ₑ c *ₑ e *ₑ invₑ(K ^ₑ Eᵢ 2)) *ₑ
    (invₑ(s) *ₑ Expr.app1 .arctan ((Eᵢ 1 +ₑ Eᵢ 2 *ₑ y) *ₑ invₑ(s)) +ₑ
      (invₑ(Eᵢ 6) *ₑ logAbs (Eᵢ 1 -ₑ y ^ₑ Eᵢ 3) -ₑ invₑ(Eᵢ 2) *ₑ logAbs (Eᵢ 1 -ₑ y)))

set_option maxHeartbeats 600000 in
/-- Use a signed cube-root scale and absolute logarithms. -/
def rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm with
  id := rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.id ++ "AbsoluteValueForm"
  result := linearQuadraticBinomialCubeRootPrimitive }

def rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a=c=d=1`, `b=3`, at `x=0`. -/
theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm.result
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, linearQuadraticBinomialCubeRootPrimitive] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real,
    realWithHeads_pow_eq, one_third_int_or_iff, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation, neg_one_mul] at hc hF ⊢
  obtain ⟨hcoef, hc, hd, _, hb⟩ := hc
  have hcoef' : b ^ 2 * c ^ 2 - 0 * b * c * d + 0 ^ 2 * d ^ 2 - 3 * a * b * d ^ 2 = 0 := by
    linear_combination b * hcoef
  have hB' : 2 * b * c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hc
  have hB : 2 * b * c - 0 * d ≠ 0 := by simpa using hB'
  let B := 2 * b * c
  let K₀ := 3 * b * d ^ 2 * B
  let K := K₀ * ((K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let S (x : ℝ) := (a + b * x ^ 2) ^ (1 * 3⁻¹ : ℝ)
  let Y (x : ℝ) := (B - b * (c + d * x)) * (K * S x)⁻¹
  have hn (v : ℝ) (hp : 0 < a + b * v ^ 2) (hl : c + d * v ≠ 0) :
      K ≠ 0 ∧ K * S v ≠ 0 ∧ 1 - Y v ^ 3 ≠ 0 ∧
        ∃ dy, HasDerivAt Y dy v ∧ dy / (1 - Y v ^ 3) = -(K ^ 2 / (3 * b * d)) / ((c + d * v) * S v) := by
    have eq := quadratic_cube_root_linear_fraction (t := v) hb hd hB hcoef'
      (by simpa using hp) hl
    simpa only [zero_mul, sub_zero, add_zero] using eq
  have H : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ≠ 0 := hF.mono fun v h =>
    ⟨(real_with_heads_pow_defined_thirds E _).1.1 h.1, left_ne_zero_of_mul h.2⟩
  obtain ⟨hp, hl⟩ := H.self_of_nhds
  obtain ⟨hk, _, hy, dy, dY, hdy⟩ := hn t hp hl
  have dF := (((cubic_binomial_normalized_slopes hy).2.1).comp t dY).const_mul (-3 * b * d * (K ^ 2)⁻¹)
  rw [one_div, ← div_eq_inv_mul, hdy] at dF
  refine ⟨_, _, dF, ?_, ?_⟩
  · change 1 * ((c + d * t) * S t)⁻¹ =
      (-3 * b * d * (K ^ 2)⁻¹) * (-(K ^ 2 / (3 * b * d)) / ((c + d * t) * S t))
    have hs : S t ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    change K ≠ 0 at hk
    generalize K = W at hk ⊢
    generalize S t = U at hs ⊢
    field_simp [hb, hd, hk, hl, hs]
  · filter_upwards [H] with v ⟨hp, hl⟩
    obtain ⟨hk, hks, hy, _, _, _⟩ := hn v hp hl
    have hy' := (cubic_binomial_normalized_slopes hy).1
    have hK₀ : K₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 2 hd)) hB'
    have hKpos : 0 < (K₀ ^ 2) ^ (1 * 3⁻¹ : ℝ) := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hK₀) _
    have hKdef : (PowerExtension.realWithHeads E).powDefined (K₀ ^ 2) (1 * 3⁻¹) := .inl (sq_pos_of_ne_zero hK₀)
    have hSdef : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ 2) (1 * 3⁻¹) := .inl hp
    have ar (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctan z = Real.arctan z := rfl
    have ad (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctanDefined z := trivial
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | exact hKdef | exact hSdef | exact hKpos.ne' | exact pow_ne_zero 2 hk | exact hks | exact hy | exact hy' | exact ad _ | trivial | positivity
    · simp only [ar, Function.comp_apply, Y, S, K, K₀, B, sub_eq_add_neg, neg_mul]

end OSR.Rubi
