module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Primitives of linear fractions with a cubic binomial to the one-third power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "Eᵢ" => Expr.int
local notation "Eᵥ" => Expr.var
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixr:80 " ^ₑ " => Expr.pow
local notation "invₑ(" e ")" => (e ^ₑ Eᵢ (-1))
local notation "thirdₑ" => (Eᵢ 1 *ₑ invₑ(Eᵢ 3))
local notation "Bₑ" => Eᵥ "b"
local notation "Cₑ" => Eᵥ "c"
local notation "Dₑ" => Eᵥ "d"
local notation "Xₑ" => (Dₑ *ₑ Eᵥ "x" *ₑ invₑ(Cₑ))
local notation "Kₑ" => (Bₑ *ₑ invₑ((Bₑ ^ₑ Eᵢ 2) ^ₑ thirdₑ))
local notation "Wₑ" => ((Eᵥ "a" +ₑ Bₑ *ₑ (Eᵥ "x" ^ₑ Eᵢ 3)) ^ₑ thirdₑ)
local notation "Uₑ" => (Dₑ *ₑ invₑ(Cₑ *ₑ Kₑ) *ₑ Wₑ)
local notation "Qₑ" => (Eᵢ 2 ^ₑ thirdₑ)
local notation "Yₑ" => ((Xₑ +ₑ Eᵢ (-1)) *ₑ invₑ((Qₑ ^ₑ Eᵢ 2) *ₑ Uₑ))
local notation "Zₑ" => ((Xₑ +ₑ Eᵢ 2) *ₑ invₑ(Uₑ))

/-- The real primitive of `1 / (1 - y³)`, for the expression `y`. -/
def cubicLinearFractionPrimitive (y : Expr) : Expr :=
  let s := Expr.app2 .root (Eᵢ 3) (Eᵢ 2)
  let logAbs (u : Expr) := Expr.app1 .ln (.app1 .abs u)
  let diff (k : Expr) := Eᵢ 1 +ₑ Eᵢ (-1) *ₑ k
  invₑ(s) *ₑ Expr.app1 .arctan ((Eᵢ 1 +ₑ Eᵢ 2 *ₑ y) *ₑ invₑ(s)) +ₑ
    (invₑ(Eᵢ 6) *ₑ logAbs (diff (y ^ₑ Eᵢ 3)) +ₑ Eᵢ (-1) *ₑ invₑ(Eᵢ 2) *ₑ logAbs (diff y))

/-- The real primitive of `y / (1 - y³)`, for the expression `y`. -/
def cubicLinearFractionNumeratorPrimitive (y : Expr) : Expr :=
  let s := Expr.app2 .root (Eᵢ 3) (Eᵢ 2)
  let logAbs (u : Expr) := Expr.app1 .ln (.app1 .abs u)
  let diff (k : Expr) := Eᵢ 1 +ₑ Eᵢ (-1) *ₑ k
  (invₑ(Eᵢ 6) *ₑ logAbs (diff (y ^ₑ Eᵢ 3)) +ₑ Eᵢ (-1) *ₑ invₑ(Eᵢ 2) *ₑ logAbs (diff y)) +ₑ
    Eᵢ (-1) *ₑ (invₑ(s) *ₑ Expr.app1 .arctan ((Eᵢ 1 +ₑ Eᵢ 2 *ₑ y) *ₑ invₑ(s)))

/-- Scale the cubic substitution by the signed cube root of `b` and use absolute values in the logs.
The expression is defined at every point where the real source integrand has a value near it. -/
def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm : CalculusRule :=
  { rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm with
    id := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.id ++ "AbsoluteValueForm"
    result := Eᵢ 3 *ₑ invₑ(Eᵢ 2 *ₑ Qₑ *ₑ Cₑ *ₑ Kₑ) *ₑ cubicLinearFractionPrimitive Yₑ }

/-- The same real normalization for the linear numerator, with the substitution `(X + 2)/U`. -/
def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm : CalculusRule :=
  { rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm with
    id := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.id ++ "AbsoluteValueForm"
    result := Eᵢ 3 *ₑ Eᵥ "f" *ₑ invₑ(Kₑ *ₑ Dₑ) *ₑ cubicLinearFractionPrimitive Zₑ }

private theorem normalized_cubic_root_derivative {a b c d t : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : 0 < a + b * t ^ 3) :
    let k := b * ((b ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
    let X (v : ℝ) := d * v * c⁻¹
    let U (v : ℝ) := d * (c * k)⁻¹ * (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
    k ≠ 0 ∧ k ^ 3 = b ∧ U t ≠ 0 ∧ U t ^ 3 * (c * k) ^ 3 = d ^ 3 * (a + b * t ^ 3) ∧
      HasDerivAt X (d * c⁻¹) t ∧ HasDerivAt U (d * c⁻¹ * X t ^ 2 / U t ^ 2) t := by
  let k := b * ((b ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let X (v : ℝ) := d * v * c⁻¹
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  let U (v : ℝ) := d * (c * k)⁻¹ * W v
  have hK := (rpow_thirds (sq_pos_of_ne_zero hb)).1
  have hk : k ≠ 0 := mul_ne_zero hb (inv_ne_zero (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hb) _).ne')
  have k3 : k ^ 3 = b := by dsimp only [k]; rw [mul_pow, inv_pow, hK]; field_simp
  obtain ⟨hw, w3, wD⟩ := hasDerivAt_cubic_cube_root hp
  change 0 < W t at hw
  have hU : U t ≠ 0 := mul_ne_zero (mul_ne_zero hd (inv_ne_zero (mul_ne_zero hc hk))) hw.ne'
  refine ⟨hk, k3, hU, ?_, ?_, ?_⟩
  · dsimp only [U]; rw [mul_pow, mul_pow, inv_pow, w3]; field_simp
  · simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).mul_const c⁻¹
  · refine (wD.const_mul (d * (c * k)⁻¹)).congr_deriv ?_
    change d * (c * k)⁻¹ * (b * t ^ 2 / W t ^ 2) = d * c⁻¹ * (d * t * c⁻¹) ^ 2 / (d * (c * k)⁻¹ * W t)^2
    rw [← k3]
    field_simp [hw.ne']

private theorem substitution_of_cubic_minus_one {X U : ℝ → ℝ} {t δ : ℝ}
    (dx : HasDerivAt X δ t) (du : HasDerivAt U (δ * X t ^ 2 / U t ^ 2) t)
    (hu : U t ≠ 0) (eq : U t ^ 3 = X t ^ 3 - 1) (hp : 1 + X t ≠ 0) :
    let q := (2 : ℝ) ^ (1 * 3⁻¹ : ℝ)
    let Y (v : ℝ) := (X v + -1) * (q ^ 2 * U v)⁻¹
    1 - Y t ^ 3 ≠ 0 ∧ HasDerivAt Y (δ * (X t ^ 2 - 1) / (q ^ 2 * U t ^ 4)) t ∧
      (δ * (X t ^ 2 - 1) / (q ^ 2 * U t ^ 4)) / (1 - Y t ^ 3) = 2 * q * δ / (3 * (1 + X t) * U t) := by
  let q := (2 : ℝ) ^ (1 * 3⁻¹ : ℝ)
  have q3 : q ^ 3 = 2 := (rpow_thirds (by norm_num : (2 : ℝ) > 0)).1
  have q0 : q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (2 : ℝ) > 0) _).ne'
  have nq := mul_ne_zero (pow_ne_zero 2 q0) hu
  have hminus : X t - 1 ≠ 0 := fun h => (pow_ne_zero 3 hu) (by rw [eq, sub_eq_zero.1 h]; norm_num)
  have fac : 1 - ((X t + -1) * (q ^ 2 * U t)⁻¹) ^ 3 =
      3 * (X t - 1) * (1 + X t) ^ 2 / (4 * U t ^ 3) := by
    rw [mul_pow, inv_pow, mul_pow, ← pow_mul, show q ^ (2 * 3) = (q ^ 3) ^ 2 by ring, q3]
    field_simp
    linear_combination 16 * eq
  have nfac : 1 - ((X t + -1) * (q ^ 2 * U t)⁻¹) ^ 3 ≠ 0 := by
    rw [fac]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hminus) (pow_ne_zero 2 hp))
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu))
  refine ⟨nfac, ?_, ?_⟩
  · have h := ((dx.add_const (-1)).div (du.const_mul (q ^ 2)) nq).congr_deriv (show _ = δ * (X t ^ 2 - 1) / (q ^ 2 * U t ^ 4) by
      field_simp
      linear_combination δ * eq)
    exact h.congr_of_eventuallyEq (.of_forall fun _ => by simp only [q, Pi.div_apply, div_eq_mul_inv])
  · change (δ * (X t ^ 2 - 1) / (q ^ 2 * U t ^ 4)) / (1 - ((X t + -1) * (q ^ 2 * U t)⁻¹) ^ 3) = 2 * q * δ / (3 * (1 + X t) * U t)
    rw [fac]
    field_simp
    linear_combination (2 * δ * (1 - X t ^ 2)) * q3

private theorem shifted_substitution_of_cubic_plus_two {X U : ℝ → ℝ} {t δ : ℝ}
    (dx : HasDerivAt X δ t) (du : HasDerivAt U (δ * X t ^ 2 / U t ^ 2) t)
    (hu : U t ≠ 0) (eq : U t ^ 3 = X t ^ 3 + 2) (hp : 1 + X t ≠ 0) :
    let Z (v : ℝ) := (X v + 2) * (U v)⁻¹
    1 - Z t ^ 3 ≠ 0 ∧ HasDerivAt Z (2 * δ * (1 - X t ^ 2) / U t ^ 4) t ∧
      (2 * δ * (1 - X t ^ 2) / U t ^ 4) / (1 - Z t ^ 3) = δ * (X t - 1) / (3 * (1 + X t) * U t) := by
  have fac : 1 - ((X t + 2) * (U t)⁻¹) ^ 3 = -(6 * (1 + X t) ^ 2) / U t ^ 3 := by
    rw [mul_pow, inv_pow]
    field_simp
    linear_combination eq
  refine ⟨by rw [fac]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp))) (pow_ne_zero 3 hu), ?_, ?_⟩
  · have h := ((dx.add_const 2).div du hu).congr_deriv (show _ = 2 * δ * (1 - X t ^ 2) / U t ^ 4 by
      field_simp
      linear_combination δ * eq)
    exact h.congr_of_eventuallyEq (.of_forall fun _ => by simp only [Pi.div_apply, div_eq_mul_inv])
  · dsimp
    rw [fac]
    field_simp
    ring

local notation "rule50" => rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm

def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = d = 1`, at `x = 2`. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads rule50 .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" (rule50).conditions (rule50).body (rule50).result
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm,
    rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, cubicLinearFractionPrimitive] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real,
    realWithHeads_pow_eq, one_third_int_or_iff, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation, neg_one_mul, ← sub_eq_add_neg] at hF ⊢
  obtain ⟨hr, hc, hd, _, hb⟩ := hc
  let k := b * ((b ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let q := (2 : ℝ) ^ (1 * 3⁻¹ : ℝ)
  let X (v : ℝ) := d * v * c⁻¹
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  let U (v : ℝ) := d * (c * k)⁻¹ * W v
  let Y (v : ℝ) := (X v + -1) * (q ^ 2 * U v)⁻¹
  have hX (v : ℝ) : c + d * v = c * (1 + X v) := by dsimp only [X]; field_simp
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have n (v : ℝ) (hqv : 0 < a + b * v ^ 3) (hl : c + d * v ≠ 0) :
      k ≠ 0 ∧ U v ≠ 0 ∧ 1 - Y v ^ 3 ≠ 0 ∧
        HasDerivAt Y (d * c⁻¹ * (X v ^ 2 - 1) / (q ^ 2 * U v ^ 4)) v ∧
        (d * c⁻¹ * (X v ^ 2 - 1) / (q ^ 2 * U v ^ 4)) / (1 - Y v ^ 3) =
          2 * q * (d * c⁻¹) / (3 * (1 + X v) * U v) := by
    obtain ⟨hk, hk3, hu, hrel, dx, du⟩ := normalized_cubic_root_derivative hb hc hd hqv
    have eq : U v ^ 3 = X v ^ 3 - 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero hc hk))
      rw [show U v ^ 3 * (c * k) ^ 3 = _ from hrel, show (c * k) ^ 3 = c ^ 3 * b by rw [mul_pow, show k ^ 3 = b from hk3]]
      dsimp only [X]
      field_simp
      linear_combination hr
    have hp : 1 + X v ≠ 0 := right_ne_zero_of_mul ((hX v) ▸ hl)
    exact ⟨hk, hu, substitution_of_cubic_minus_one dx du hu eq hp⟩
  have hN : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 ∧ c + d * v ≠ 0 := hF.mono fun v h => ⟨(real_with_heads_pow_defined_thirds E _).1.1 h.1, left_ne_zero_of_mul h.2⟩
  obtain ⟨ht, hl⟩ := hN.self_of_nhds
  obtain ⟨hk, hu, ny, dy, ddy⟩ := n t ht hl
  have dF := (((cubic_binomial_normalized_slopes ny).2.1).comp t dy).const_mul (3 * (2 * q * c * k)⁻¹)
  rw [one_div, ← div_eq_inv_mul, ddy] at dF
  refine ⟨_, _, dF, ?_, ?_⟩
  · change 1 * ((c + d * t) * W t)⁻¹ = 3 * (2 * q * c * k)⁻¹ * (2 * q * (d * c⁻¹) / (3 * (1 + X t) * U t))
    rw [hX t]
    have hw : W t ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hL : 1 + X t ≠ 0 := right_ne_zero_of_mul ((hX t) ▸ hl)
    dsimp only [U]
    field_simp [hq.ne']
  · filter_upwards [hN] with v ⟨hp, hl⟩
    obtain ⟨hk, hu, ny, _, _⟩ := n v hp hl
    have hy := (cubic_binomial_normalized_slopes ny).1
    have hV : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ 3) (1 * 3⁻¹) := .inl hp
    have hqD : (PowerExtension.realWithHeads E).powDefined (2 : ℝ) (1 * 3⁻¹) := .inl (by norm_num)
    have hbD : (PowerExtension.realWithHeads E).powDefined (b ^ 2) (1 * 3⁻¹) := .inl (sq_pos_of_ne_zero hb)
    have ar (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctan z = Real.arctan z := rfl
    have ad (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctanDefined z := trivial
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact ad _ | trivial | positivity
    · simp only [ar, Function.comp_apply, Y, X, U, W, k, q, sub_eq_add_neg, neg_mul]

local notation "rule52" => rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm

def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 2`, `b = c = d = f = 1`, `e = -1`, at `x = 0`. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads rule52 .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" (rule52).conditions (rule52).body (rule52).result
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm,
    rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, cubicLinearFractionPrimitive] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real,
    realWithHeads_pow_eq, one_third_int_or_iff, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation, neg_one_mul, ← sub_eq_add_neg] at hF ⊢
  obtain ⟨he, hr, _, _, hc, hd, _, hb⟩ := hc
  let k := b * ((b ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let X (v : ℝ) := d * v * c⁻¹
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  let U (v : ℝ) := d * (c * k)⁻¹ * W v
  let Z (v : ℝ) := (X v + 2) * (U v)⁻¹
  have hX (v : ℝ) : c + d * v = c * (1 + X v) := by dsimp only [X]; field_simp
  have n (v : ℝ) (hqv : 0 < a + b * v ^ 3) (hl : c + d * v ≠ 0) :
      k ≠ 0 ∧ U v ≠ 0 ∧ 1 - Z v ^ 3 ≠ 0 ∧
        HasDerivAt Z (2 * (d * c⁻¹) * (1 - X v ^ 2) / U v ^ 4) v ∧
        (2 * (d * c⁻¹) * (1 - X v ^ 2) / U v ^ 4) / (1 - Z v ^ 3) =
          (d * c⁻¹) * (X v - 1) / (3 * (1 + X v) * U v) := by
    obtain ⟨hk, hk3, hu, hrel, dx, du⟩ := normalized_cubic_root_derivative hb hc hd hqv
    have eq : U v ^ 3 = X v ^ 3 + 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero hc hk))
      rw [show U v ^ 3 * (c * k) ^ 3 = _ from hrel, show (c * k) ^ 3 = c ^ 3 * b by rw [mul_pow, show k ^ 3 = b from hk3]]
      dsimp only [X]
      field_simp
      linear_combination -hr
    have hp : 1 + X v ≠ 0 := right_ne_zero_of_mul ((hX v) ▸ hl)
    exact ⟨hk, hu, shifted_substitution_of_cubic_plus_two dx du hu eq hp⟩
  have hN : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 ∧ c + d * v ≠ 0 := hF.mono fun v h => ⟨(real_with_heads_pow_defined_thirds E _).1.1 h.1, left_ne_zero_of_mul h.2⟩
  obtain ⟨ht, hl⟩ := hN.self_of_nhds
  obtain ⟨hk, hu, ny, dy, ddy⟩ := n t ht hl
  have dF := (((cubic_binomial_normalized_slopes ny).2.1).comp t dy).const_mul (3 * f * (k * d)⁻¹)
  rw [one_div, ← div_eq_inv_mul, ddy] at dF
  refine ⟨_, _, dF, ?_, ?_⟩
  · change (e + f * t) * ((c + d * t) * W t)⁻¹ = 3 * f * (k * d)⁻¹ * ((d * c⁻¹) * (X t - 1) / (3 * (1 + X t) * U t))
    rw [hX t]
    have hw : W t ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hL : 1 + X t ≠ 0 := right_ne_zero_of_mul ((hX t) ▸ hl)
    dsimp only [U, X] at ⊢
    field_simp
    linear_combination (t * d + c)⁻¹ * he
  · filter_upwards [hN] with v ⟨hp, hl⟩
    obtain ⟨hk, hu, ny, _, _⟩ := n v hp hl
    have hy := (cubic_binomial_normalized_slopes ny).1
    have hV : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ 3) (1 * 3⁻¹) := .inl hp
    have hbD : (PowerExtension.realWithHeads E).powDefined (b ^ 2) (1 * 3⁻¹) := .inl (sq_pos_of_ne_zero hb)
    have ar (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctan z = Real.arctan z := rfl
    have ad (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctanDefined z := trivial
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact ad _ | trivial | positivity
    · simp only [ar, Function.comp_apply, Z, X, U, W, k, sub_eq_add_neg, neg_mul]

private theorem unshifted_substitution_of_cubic_plus_two {X U : ℝ → ℝ} {t δ : ℝ}
    (dx : HasDerivAt X δ t) (du : HasDerivAt U (δ * X t ^ 2 / U t ^ 2) t)
    (hu : U t ≠ 0) (eq : U t ^ 3 = X t ^ 3 + 2) :
    let V (v : ℝ) := X v * (U v)⁻¹
    1 - V t ^ 3 ≠ 0 ∧ HasDerivAt V (2 * δ / U t ^ 4) t ∧
      V t * (2 * δ / U t ^ 4) / (1 - V t ^ 3) = δ * X t / U t ^ 2 := by
  have fac : 1 - (X t * (U t)⁻¹) ^ 3 = 2 / U t ^ 3 := by
    rw [mul_pow, inv_pow]
    field_simp
    linear_combination eq
  refine ⟨by rw [fac]; exact div_ne_zero (by norm_num) (pow_ne_zero 3 hu), ?_, ?_⟩
  · have h := (dx.div du hu).congr_deriv (show _ = 2 * δ / U t ^ 4 by
      field_simp
      linear_combination δ * eq)
    exact h.congr_of_eventuallyEq (.of_forall fun _ => by simp only [Pi.div_apply, div_eq_mul_inv])
  · dsimp
    rw [fac]
    field_simp

/-- The signed real normalization with absolute logarithms for a two-thirds power. -/
def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm : CalculusRule :=
  { rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm with
    id := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.id ++ "AbsoluteValueForm"
    result := Dₑ *ₑ invₑ(Eᵢ 2 *ₑ (Cₑ ^ₑ Eᵢ 2) *ₑ (Kₑ ^ₑ Eᵢ 2)) *ₑ
      (cubicLinearFractionNumeratorPrimitive (Xₑ *ₑ invₑ(Uₑ)) +ₑ Eᵢ (-3) *ₑ cubicLinearFractionNumeratorPrimitive Zₑ) }

local notation "rule55" => rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm

def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 2`, `b = c = d = 1`, at `x = 0`. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.heads rule55 .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" (rule55).conditions (rule55).body (rule55).result
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm,
    rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, cubicLinearFractionNumeratorPrimitive] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real,
    realWithHeads_pow_eq, one_third_int_or_iff, or_iff_of_two_thirds_not_int, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation, neg_one_mul, ← sub_eq_add_neg] at hF ⊢
  obtain ⟨hr, hc, hd, _, hb⟩ := hc
  let k := b * ((b ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹
  let X (v : ℝ) := d * v * c⁻¹
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  let U (v : ℝ) := d * (c * k)⁻¹ * W v
  let Z (v : ℝ) := (X v + 2) * (U v)⁻¹
  let V (v : ℝ) := X v * (U v)⁻¹
  have hX (v : ℝ) : c + d * v = c * (1 + X v) := by dsimp only [X]; field_simp
  have n (v : ℝ) (hqv : 0 < a + b * v ^ 3) (hl : c + d * v ≠ 0) :
      k ≠ 0 ∧ U v ≠ 0 ∧ 1 - V v ^ 3 ≠ 0 ∧ HasDerivAt V (2 * (d * c⁻¹) / U v ^ 4) v ∧
        V v * (2 * (d * c⁻¹) / U v ^ 4) / (1 - V v ^ 3) = (d * c⁻¹) * X v / U v ^ 2 ∧
        1 - Z v ^ 3 ≠ 0 ∧
        HasDerivAt Z (2 * (d * c⁻¹) * (1 - X v ^ 2) / U v ^ 4) v ∧
        (2 * (d * c⁻¹) * (1 - X v ^ 2) / U v ^ 4) / (1 - Z v ^ 3) =
          (d * c⁻¹) * (X v - 1) / (3 * (1 + X v) * U v) := by
    obtain ⟨hk, hk3, hu, hrel, dx, du⟩ := normalized_cubic_root_derivative hb hc hd hqv
    have eq : U v ^ 3 = X v ^ 3 + 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero hc hk))
      rw [show U v ^ 3 * (c * k) ^ 3 = _ from hrel, show (c * k) ^ 3 = c ^ 3 * b by rw [mul_pow, show k ^ 3 = b from hk3]]
      dsimp only [X]
      field_simp
      linear_combination -hr
    have hp : 1 + X v ≠ 0 := right_ne_zero_of_mul ((hX v) ▸ hl)
    obtain ⟨nv, dv, ddv⟩ := unshifted_substitution_of_cubic_plus_two dx du hu eq
    exact ⟨hk, hu, nv, dv, ddv, shifted_substitution_of_cubic_plus_two dx du hu eq hp⟩
  have hN : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 ∧ c + d * v ≠ 0 := hF.mono fun v h => ⟨(real_with_heads_pow_defined_thirds E _).2.1.1 h.1, left_ne_zero_of_mul h.2⟩
  obtain ⟨ht, hl⟩ := hN.self_of_nhds
  obtain ⟨hk, hu, nv, dv, ddv, nz, dz, ddz⟩ := n t ht hl
  have derivV := (cubic_binomial_normalized_slopes nv).2.2.comp t dv
  have derivZ := (cubic_binomial_normalized_slopes nz).2.2.comp t dz
  rw [div_mul_eq_mul_div, ddv] at derivV
  have eqZ : Z t / (1 - Z t ^ 3) * (2 * (d * c⁻¹) * (1 - X t ^ 2) / U t ^ 4) =
      Z t * ((d * c⁻¹) * (X t - 1) / (3 * (1 + X t) * U t)) := by
    rw [← ddz]
    ring
  rw [eqZ] at derivZ
  have dF := (derivV.fun_add (derivZ.const_mul (-3))).const_mul (d * (2 * c ^ 2 * k ^ 2)⁻¹)
  refine ⟨_, _, dF, ?_, ?_⟩
  · rw [(rpow_thirds ht).2.1, hX t]
    have hw : W t ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hL : 1 + X t ≠ 0 := right_ne_zero_of_mul ((hX t) ▸ hl)
    change 1 * (c * (1 + X t) * W t ^ 2)⁻¹ = d * (2 * c ^ 2 * k ^ 2)⁻¹ * _
    dsimp only [Z, U, X] at ⊢
    field_simp
    ring
  · filter_upwards [hN] with v ⟨hp, hl⟩
    obtain ⟨hk, hu, nv, _, _, nz, _, _⟩ := n v hp hl
    have hv := (cubic_binomial_normalized_slopes nv).1
    have hz := (cubic_binomial_normalized_slopes nz).1
    have hV : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ 3) (1 * 3⁻¹) := .inl hp
    have hbD : (PowerExtension.realWithHeads E).powDefined (b ^ 2) (1 * 3⁻¹) := .inl (sq_pos_of_ne_zero hb)
    have ar (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctan z = Real.arctan z := rfl
    have ad (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).arctanDefined z := trivial
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact ad _ | trivial | positivity
    · simp only [ar, Function.comp_apply, V, Z, X, U, W, k, sub_eq_add_neg, neg_mul]


end OSR.Rubi
