module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubicToBiquadratic
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.IsolatedCutPoints
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.VariesQuadratic

@[expose] public section
noncomputable section

namespace OSR.Rubi

/-! # Linear fractions for the two cubic-to-biquadratic substitutions

Both signs use one scaled radical and two complementary Möbius charts. The direct chart
keeps the printed substitution; the reciprocal chart covers its pole.
-/

namespace CubicToBiquadraticCharts

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local notation "−ₑ" x:75 => Expr.app2 BinaryOperation.mul (Expr.int (-1)) x
local notation x:75 " ^ₑ " n:76 => Expr.pow x (Expr.int n)
local notation "√ₑ" x:75 => Expr.app2 BinaryOperation.root x (Expr.int 2)

def printed (neg : Bool) : CalculusRule := if neg then
  rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution else
  rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution

def s (neg : Bool) : Expr := if neg then −ₑ (√ₑ (.int 3)) else √ₑ (.int 3)
def q (neg : Bool) : Expr := (.int 1 +ₑ s neg) *ₑ .var "f" *ₑ (.var "e" ^ₑ (-1))
def directDenom (neg : Bool) : Expr := .int 1 +ₑ s neg +ₑ q neg *ₑ .var "x"
def reciprocalDenom (neg : Bool) : Expr := s neg +ₑ .int (-1) +ₑ (−ₑ (q neg *ₑ .var "x"))
def denomExpr (neg rev : Bool) : Expr := if rev then reciprocalDenom neg else directDenom neg
def coordinate (neg rev : Bool) : Expr := denomExpr neg (!rev) *ₑ (denomExpr neg rev ^ₑ (-1))
def directPoleCoeff (neg : Bool) : Expr := (.int 1 +ₑ (−ₑ (s neg))) *ₑ .var "d" +ₑ (−ₑ (.var "c" *ₑ q neg))
def reciprocalPoleCoeff (neg : Bool) : Expr := (.int 1 +ₑ s neg) *ₑ .var "d" +ₑ (−ₑ (.var "c" *ₑ q neg))
def sourceRadicand : Expr := .var "a" +ₑ .var "b" *ₑ (.var "x" ^ₑ 3)
def quarticExpr (neg rev : Bool) (x : Expr) : Expr :=
  .var "a" *ₑ ((.int 16 *ₑ s neg *ₑ (.int 2 +ₑ (−ₑ (s neg)))) ^ₑ (-1)) *ₑ
    (if rev then (x ^ₑ 2 +ₑ .int (-1)) *ₑ ((.int 7 +ₑ .int (-4) *ₑ s neg) *ₑ (x ^ₑ 2) +ₑ .int 1)
     else (.int 1 +ₑ (−ₑ (x ^ₑ 2))) *ₑ (.int 7 +ₑ .int (-4) *ₑ s neg +ₑ (x ^ₑ 2)))
def density (neg rev : Bool) : Expr :=
  (if rev then .var "x" else .int 1) *ₑ
    (((if rev then reciprocalPoleCoeff neg +ₑ directPoleCoeff neg *ₑ .var "x" else directPoleCoeff neg +ₑ reciprocalPoleCoeff neg *ₑ .var "x") *ₑ
      √ₑ (quarticExpr neg rev (.var "x"))) ^ₑ (-1))
def coefficient (neg rev : Bool) : Expr :=
  (if rev then −ₑ (.var "f") else .var "f") *ₑ (q neg ^ₑ (-1)) *ₑ
    ((denomExpr neg rev ^ₑ 2) *ₑ √ₑ (quarticExpr neg rev (coordinate neg rev)) *ₑ ((√ₑ sourceRadicand) ^ₑ (-1)))

def chart (neg rev : Bool) (suffix : String) : CalculusRule :=
  { printed neg with
    id := (printed neg).id ++ suffix
    result := coefficient neg rev *ₑ .var "I1"
    integrals := [("I1", density neg rev)]
    substs := [("I1", coordinate neg rev)]
    excluded := [denomExpr neg rev]
    offCutComplex := [quarticExpr neg rev (coordinate neg rev)] }

private theorem slope_relation {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {r : 𝕜} (hr : r ^ 2 = 3) :
    (1 + r) ^ 3 = 2 * (5 + 3 * r) := by linear_combination (r + 3) * hr

private theorem scalar_conditions {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (neg : Bool) (env : String → 𝕜)
    (hc : AllConditionsHold I P env (printed neg).conditions) :
    let r := I.root 3 2
    let σ := if neg then -r else r
    let k := (1 + σ) * env "f" / env "e"
    I.rootDefined 3 2 ∧ σ ^ 2 = 3 ∧ k ≠ 0 ∧ env "a" ≠ 0 ∧
      env "b" = env "a" * k ^ 3 ∧ env "e" ≠ 0 := by
  have prep {r a b e f : 𝕜} (hr : r ^ 2 = 3) (ha : a ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
      (hb : b * e ^ 3 = 2 * (5 + 3 * r) * a * f ^ 3) :
      (1 + r) * f / e ≠ 0 ∧ a ≠ 0 ∧ b = a * ((1 + r) * f / e) ^ 3 ∧ e ≠ 0 := by
    have hn : 1 + r ≠ 0 := by
      intro h
      have : r = -1 := by linear_combination h
      norm_num [this] at hr
    refine ⟨div_ne_zero (mul_ne_zero hn hf) he, ha, ?_, he⟩
    rw [div_pow, mul_pow, slope_relation hr, ← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 3 he)).2
    linear_combination hb
  have out (rd : I.rootDefined 3 2) : (I.root 3 2) ^ 2 = 3 := L.root_sq _ rd
  cases neg <;> simp only [printed, rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution, Bool.false_eq_true, ite_false, ite_true] at hc ⊢
  all_goals read_derived at hc
  all_goals obtain ⟨_, ⟨rd, hb⟩, _, he, hf, _, _, ha, _⟩ := hc
  · exact ⟨rd, out rd, prep (out rd) ha he hf (by linear_combination hb)⟩
  · have hr : (-I.root 3 2) ^ 2 = 3 := by simpa only [neg_sq] using out rd
    exact ⟨rd, hr, prep hr ha he hf (by linear_combination hb)⟩

local macro "read_chart" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  simp only [denomExpr, coordinate, directDenom, reciprocalDenom, q, s, directPoleCoeff, reciprocalPoleCoeff, sourceRadicand, quarticExpr, density, coefficient, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false, Function.update_apply, String.reduceEq] $[$loc]?
  read_derived $[$loc]?
  try simp only [neg_one_mul, ← sub_eq_add_neg] $[$loc]?))

section ReadChart

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
variable (neg rev : Bool) (env : String → 𝕜)

private def signRoot : 𝕜 := if neg then -I.root 3 2 else I.root 3 2
private def slope : 𝕜 := (1 + signRoot (I := I) neg) * env "f" / env "e"
private def denom (x : 𝕜) : 𝕜 := if rev then signRoot (I := I) neg - 1 - slope (I := I) neg env * x
  else 1 + signRoot (I := I) neg + slope (I := I) neg env * x
private def y (x : 𝕜) : 𝕜 := denom (I := I) neg (!rev) env x / denom (I := I) neg rev env x
private def quartic (x : 𝕜) : 𝕜 :=
  let σ := signRoot (I := I) neg
  env "a" / (16 * σ * (2 - σ)) *
    (if rev then (x ^ 2 - 1) * ((7 - 4 * σ) * x ^ 2 + 1)
      else (1 - x ^ 2) * (7 - 4 * σ + x ^ 2))

local notation "ρ" x:80 => Function.update env "x" x
local notation "D₀" => denom (I := I) neg rev env
local notation "Y₀" => y (I := I) neg rev env
local notation "J₀" => quartic (I := I) neg rev env




private theorem read_denom (rd : I.rootDefined 3 2) (he : env "e" ≠ 0) (x : 𝕜) :
    TermIsDefined I P (ρ x) (denomExpr neg rev) ∧ exprValue I P (ρ x) (denomExpr neg rev) = D₀ x := by
  cases neg <;> cases rev <;> read_chart <;>
    simp only [denom, signRoot, slope, Bool.false_eq_true, ite_true, ite_false, div_eq_mul_inv, sub_eq_add_neg] <;>
    tauto

private theorem read_coordinate (rd : I.rootDefined 3 2) (he : env "e" ≠ 0) (x : 𝕜) (hx : D₀ x ≠ 0) :
    TermIsDefined I P (ρ x) (coordinate neg rev) ∧ exprValue I P (ρ x) (coordinate neg rev) = Y₀ x := by
  obtain ⟨hD, eD⟩ := read_denom (P := P) neg rev env rd he x
  obtain ⟨hN, eN⟩ := read_denom (P := P) neg (!rev) env rd he x
  simp only [coordinate, TermIsDefined, exprValue, Int.cast_neg, Int.cast_one, eD, eN, hD, hN,
    true_and, y, div_eq_mul_inv, Int.reduceLT, hx, ne_eq, zpow_neg_one, implies_true, not_false_eq_true, and_true]

private theorem quartic_eval (x z : 𝕜) (X : Expr)
    (hX : exprValue I P (ρ x) X = z) : exprValue I P (ρ x) (quarticExpr neg rev X) = J₀ z := by
  cases neg <;> cases rev <;> read_chart <;>
    simp only [hX, quartic, signRoot, Bool.false_eq_true, ite_true, ite_false, div_eq_mul_inv] <;>
    ring

private theorem quartic_dom (rd : I.rootDefined 3 2) (hs : signRoot (I := I) neg ^ 2 = 3)
    (x : 𝕜) (X : Expr) (hX : TermIsDefined I P (ρ x) X) : TermIsDefined I P (ρ x) (quarticExpr neg rev X) := by
  have hn : 16 * signRoot (I := I) neg * (2 - signRoot (I := I) neg) ≠ 0 := by
    have h₁ : signRoot (I := I) neg ≠ 0 := by intro h; norm_num [h] at hs
    have h₂ : 2 - signRoot (I := I) neg ≠ 0 := by
      intro h; rw [← sub_eq_zero.mp h] at hs; norm_num at hs
    exact mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂
  have h := hn
  cases neg <;> cases rev <;> simp only [signRoot, Bool.false_eq_true, ite_true, ite_false] at h <;>
    read_chart <;> tauto


private theorem read_source (x : 𝕜) :
    TermIsDefined I P (ρ x) (printed neg).body ↔
      let r := env "a" + env "b" * x ^ 3
      I.rootDefined r 2 ∧ (env "c" + env "d" * x) * I.root r 2 ≠ 0 := by
  cases neg <;> simp only [printed, Bool.false_eq_true, ite_true, ite_false,
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution] <;>
    read_derived

private theorem source_value (x : 𝕜) :
    exprValue I P (ρ x) (printed neg).body =
      (env "e" + env "f" * x) / ((env "c" + env "d" * x) * I.root (env "a" + env "b" * x ^ 3) 2) := by
  cases neg <;> simp only [printed, Bool.false_eq_true, ite_true, ite_false, div_eq_mul_inv,
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution] <;>
    read_derived

private theorem quartic_eq (hs : signRoot (I := I) neg ^ 2 = 3)
    (hb : env "b" = env "a" * slope (I := I) neg env ^ 3) {x : 𝕜} (hx : D₀ x ≠ 0) :
    J₀ (Y₀ x) = (env "a" + env "b" * x ^ 3) / D₀ x ^ 4 := by
  have hh : env "a" * (1 + (slope (I := I) neg env * x) ^ 3) = env "a" + env "b" * x ^ 3 := by rw [hb]; ring
  cases rev
  · have h := cubic_to_biquadratic_direct (a := env "a") (z := slope (I := I) neg env * x) hs hx
    simpa [quartic, y, denom, hh] using h
  · have h := cubic_to_biquadratic_reciprocal (a := env "a") (z := slope (I := I) neg env * x) hs hx
    simpa [quartic, y, denom, hh] using h

private def multiplier (x : 𝕜) : 𝕜 :=
  (if rev then -env "f" else env "f") / slope (I := I) neg env *
    (D₀ x ^ 2 * I.root (J₀ (Y₀ x)) 2 * (I.root (env "a" + env "b" * x ^ 3) 2)⁻¹)

private def pole (z : 𝕜) : 𝕜 :=
  let σ := signRoot (I := I) neg
  let a := (1 - σ) * env "d" - env "c" * slope (I := I) neg env
  let b := (1 + σ) * env "d" - env "c" * slope (I := I) neg env
  if rev then b + a * z else a + b * z

private theorem chart_transport (hs : signRoot (I := I) neg ^ 2 = 3)
    (hq : slope (I := I) neg env ≠ 0) {x : 𝕜} (hx : D₀ x ≠ 0)
    (hl : env "c" + env "d" * x ≠ 0) (hw : I.root (env "a" + env "b" * x ^ 3) 2 ≠ 0)
    (hj : I.root (J₀ (Y₀ x)) 2 ≠ 0) :
    pole (I := I) neg rev env (Y₀ x) ≠ 0 ∧ ∃ yp, HasStrictDerivAt Y₀ yp x ∧ yp ≠ 0 ∧
      (env "e" + env "f" * x) / ((env "c" + env "d" * x) * I.root (env "a" + env "b" * x ^ 3) 2) =
      multiplier (I := I) neg rev env x *
        (((if rev then Y₀ x else 1) / (pole (I := I) neg rev env (Y₀ x) * I.root (J₀ (Y₀ x)) 2)) * yp) := by
  let σ := signRoot (I := I) neg
  let k := slope (I := I) neg env
  have s0 : σ ≠ 0 := by intro h; change σ ^ 2 = 3 at hs; norm_num [h] at hs
  have base : env "f" / k * (1 + σ + k * x) = env "e" + env "f" * x := by
    have e0 : env "e" ≠ 0 := by intro h; exact hq (by simp [k, slope, h])
    have eq : k * env "e" = (1 + σ) * env "f" := div_mul_cancel₀ _ e0
    have heq : env "e" = (1 + σ) * env "f" / k := (eq_div_iff hq).2 (by rw [mul_comm, eq])
    rw [heq]
    calc
      _ = (1 + σ) * env "f" / k + (env "f" * x) * (k / k) := by ring
      _ = _ := by rw [div_self hq, mul_one]

  change env "f" / slope (I := I) neg env * (1 + signRoot (I := I) neg + slope (I := I) neg env * x) = _ at base
  cases rev
  · have h := cubic_to_biquadratic_direct_density (f := env "f") (W := I.root (env "a" + env "b" * x ^ 3) 2)
        (S := I.root (quartic (I := I) neg false env (y (I := I) neg false env x)) 2) s0 hq hw hj hx hl
    refine ⟨h.1, -2 * σ * k / denom (I := I) neg false env x ^ 2, hasStrictDerivAt_cubic_to_biquadratic_direct hx,
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) hq) (pow_ne_zero 2 hx), ?_⟩
    rw [← base]
    simpa only [multiplier, y, denom, pole, Bool.false_eq_true, Bool.not_false, ite_true, ite_false,
      div_eq_mul_inv, mul_assoc] using h.2.symm
  · have h := cubic_to_biquadratic_reciprocal_density (f := env "f") (W := I.root (env "a" + env "b" * x ^ 3) 2)
        (S := I.root (quartic (I := I) neg true env (y (I := I) neg true env x)) 2) s0 hq hw hj hx hl
    refine ⟨h.1, 2 * σ * k / denom (I := I) neg true env x ^ 2, hasStrictDerivAt_cubic_to_biquadratic_reciprocal hx,
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) hq) (pow_ne_zero 2 hx), ?_⟩
    rw [← base]
    simpa only [multiplier, y, denom, pole, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      div_eq_mul_inv, mul_assoc] using h.2.symm


private theorem read_coefficient (rd : I.rootDefined 3 2) (hs : signRoot (I := I) neg ^ 2 = 3)
    (he : env "e" ≠ 0) (hq : slope (I := I) neg env ≠ 0) (x : 𝕜) (hx : D₀ x ≠ 0)
    (dr : I.rootDefined (env "a" + env "b" * x ^ 3) 2) (dw : I.root (env "a" + env "b" * x ^ 3) 2 ≠ 0)
    (dj : I.rootDefined (J₀ (Y₀ x)) 2) :
    TermIsDefined I P (ρ x) (coefficient neg rev) ∧
      exprValue I P (ρ x) (coefficient neg rev) = multiplier (I := I) neg rev env x := by
  obtain ⟨hD, eD⟩ := read_denom (P := P) neg rev env rd he x
  obtain ⟨hY, eY⟩ := read_coordinate (P := P) neg rev env rd he x hx
  have hJ := quartic_dom neg rev env rd hs x _ hY
  have eJ := quartic_eval neg rev env x _ _ eY
  have eQ : exprValue I P (ρ x) (q neg) = slope (I := I) neg env := by
    cases neg <;> read_chart <;> simp [slope, signRoot, div_eq_mul_inv, sub_eq_add_neg]
  have hQ : TermIsDefined I P (ρ x) (q neg) := by cases neg <;> read_chart <;> tauto
  have eR : exprValue I P (ρ x) sourceRadicand = env "a" + env "b" * x ^ 3 := by read_chart
  have hR : TermIsDefined I P (ρ x) sourceRadicand := by read_chart
  cases rev <;> simp only [coefficient, Bool.false_eq_true, ite_true, ite_false, TermIsDefined, exprValue,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.reduceLT, zpow_ofNat, zpow_neg_one,
    eD, hD, eQ, hQ, eR, hR, eJ, hJ, dr, dw, dj, hq, true_and, and_true, implies_true, neg_one_mul,
    multiplier, div_eq_mul_inv, Function.update_of_ne (by decide : "f" ≠ "x")] <;> tauto

private theorem read_density (rd : I.rootDefined 3 2) (hs : signRoot (I := I) neg ^ 2 = 3)
    (he : env "e" ≠ 0) (z : 𝕜) (hp : pole (I := I) neg rev env z ≠ 0)
    (hj : I.rootDefined (J₀ z) 2) (hn : I.root (J₀ z) 2 ≠ 0) :
    TermIsDefined I P (ρ z) (density neg rev) ∧
      exprValue I P (ρ z) (density neg rev) = (if rev then z else 1) / (pole (I := I) neg rev env z * I.root (J₀ z) 2) := by
  have hJ := quartic_dom (P := P) neg rev env rd hs z (.var "x") trivial
  have eJ := quartic_eval (P := P) neg rev env z z (.var "x") (by simp [exprValue])
  have hp' := mul_ne_zero hp hn
  cases neg <;> cases rev <;>
    simp only [density, Bool.false_eq_true, ite_true, ite_false, TermIsDefined, exprValue,
      Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, Function.update_self, eJ, hJ,
      hj, true_and, and_true, div_eq_mul_inv] <;>
    simp only [pole, slope, signRoot, Bool.false_eq_true, ite_true, ite_false, sub_eq_add_neg, div_eq_mul_inv] at hp' ⊢ <;>
    simp only [directPoleCoeff, reciprocalPoleCoeff, q, s, TermIsDefined, exprValue, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.reduceLT,
      zpow_neg_one, String.reduceEq, Function.update_apply, Bool.false_eq_true, ite_true, ite_false,
      rd, he, not_false_eq_true, true_and, and_true, neg_one_mul, hp', implies_true] <;> tauto


private theorem denominator_diff (x : 𝕜) : DifferentiableAt 𝕜 D₀ x := by
  cases rev <;> unfold denom <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

private theorem isolated_denom (L : InterpretationLaws I P) (F : Expr) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" (printed neg).conditions F [denomExpr neg rev] := by
  intro env hc t _ e hem
  obtain rfl : e = denomExpr neg rev := List.mem_singleton.1 hem
  obtain ⟨rd, _, hq, _, _, he⟩ := scalar_conditions L neg env (L.allConditionsHold_of_conditions hc)
  have hp := eventually_ne_zero_linear (1 + signRoot (I := I) neg) hq t
  have hm := eventually_ne_zero_linear (signRoot (I := I) neg - 1) (neg_ne_zero.mpr hq) t
  have hd : ∀ᶠ x in 𝓝[≠] t, denom (I := I) neg rev env x ≠ 0 := by
    cases rev
    · exact hp
    · exact hm.mono fun x hx => by simpa [denom, slope, signRoot, sub_eq_add_neg] using hx
  refine hd.mono fun x hx => ?_
  obtain ⟨h, e⟩ := read_denom (P := P) neg rev env rd he x
  have l := L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" x) (denomExpr neg rev)
  exact ⟨l.2.2 h, (l.1.trans e).symm ▸ hx⟩

private theorem substitution_chart (L : InterpretationLaws I P) (Q : SquareRootLaws I) (F : Expr)
    (hF : ∀ η, DefinedWithPowers I P η F → TermIsDefined I P η (printed neg).body)
    (hV : ∀ η, evalWithPowers I P η F = exprValue I P η (printed neg).body)
    (hJ : ∀ η : String → 𝕜, ∀ x : 𝕜, denom (I := I) neg rev η x ≠ 0 →
      η "b" = η "a" * slope (I := I) neg η ^ 3 → signRoot (I := I) neg ^ 2 = 3 →
      DefinedWithPowers I P (Function.update η "x" x) F →
        I.rootDefined (quartic (I := I) neg rev η (y (I := I) neg rev η x)) 2) :
    SubstitutionHoldsForAllExponents I P "x" (printed neg).conditions (undefinedAtZerosOf F [denomExpr neg rev])
      (coefficient neg rev *ₑ .var "I1") [("I1", density neg rev)] [("I1", coordinate neg rev)] := by
  refine L.substitution_holds_with_locally_constant_factor (F := (printed neg).body) (fun η =>
    exprValue I P η (denomExpr neg rev) ≠ 0 ∧ DefinedWithPowers I P η F) ?_ ?_ ?_ ?_
  · cases neg <;> cases rev <;> decide
  · intro η h
    obtain ⟨h₁, h₂⟩ := (definedWithPowers_excludedExpressionsNonzero I P η F [denomExpr neg rev]).1 h
    exact ⟨hF _ h₁, (L.evalWithPowers_eq_exprValue_and_defined_iff η _).1 ▸ (h₂ _ (by simp)).2, h₁⟩
  · intro η
    rw [evalWithPowers_excludedExpressionsNonzero, hV]
  intro env hc t ht
  obtain ⟨rd, hs, hq, _, hb, he⟩ := scalar_conditions L neg env hc
  let D₁ := denom (I := I) neg rev env
  let Y₁ := y (I := I) neg rev env
  let J₁ := quartic (I := I) neg rev env
  let r (x : 𝕜) := env "a" + env "b" * x ^ 3
  have data : ∀ᶠ x in 𝓝 t, D₁ x ≠ 0 ∧ I.rootDefined (r x) 2 ∧ (env "c" + env "d" * x) ≠ 0 ∧
      I.root (r x) 2 ≠ 0 ∧ I.rootDefined (J₁ (Y₁ x)) 2 := ht.mono fun x ⟨hx, hd, hf⟩ => by
    have d0 : denom (I := I) neg rev env x ≠ 0 := (read_denom (P := P) neg rev env rd he x).2 ▸ hd
    obtain ⟨dr, h⟩ := (read_source (I := I) (P := P) neg env x).1 hx
    exact ⟨d0, dr, left_ne_zero_of_mul h, right_ne_zero_of_mul h, hJ env x d0 hb hs hf⟩
  have loc := eventually_cubic_to_biquadratic_factor Q (t := t) (.of_forall (denominator_diff neg rev env))
    (.of_forall fun x => show DifferentiableAt 𝕜 r x by fun_prop)
    (J := J₁ ∘ Y₁) (data.mono fun x ⟨hd, dr, _, hw, dj⟩ =>
      ⟨hd, fun h => hw (sq_eq_zero_iff.1 ((Q.sq _ dr).trans h)), dr, dj, quartic_eq neg rev env hs hb hd⟩)
  refine ⟨multiplier (I := I) neg rev env t, fun x => if rev then
      2 * signRoot (I := I) neg * slope (I := I) neg env / D₁ x ^ 2
    else -2 * signRoot (I := I) neg * slope (I := I) neg env / D₁ x ^ 2, ?_⟩
  filter_upwards [data, loc] with x ⟨hd, dr, hl, hw, dj⟩ hlc
  have j0 : J₁ (Y₁ x) ≠ 0 := by
    change quartic (I := I) neg rev env (y (I := I) neg rev env x) ≠ 0

    rw [quartic_eq neg rev env hs hb hd]
    exact div_ne_zero (fun h => hw (sq_eq_zero_iff.1 ((Q.sq _ dr).trans h))) (pow_ne_zero 4 hd)
  have hj : I.root (J₁ (Y₁ x)) 2 ≠ 0 := fun h => j0 (by rw [← Q.sq _ dj, h, zero_pow (by decide)])
  obtain ⟨hp, yp, hder, hder0, hid⟩ := chart_transport neg rev env hs hq hd hl hw hj
  obtain ⟨dy, ey⟩ := read_coordinate (P := P) neg rev env rd he x hd
  obtain ⟨dk, ek⟩ := read_coefficient (P := P) neg rev env rd hs he hq x hd dr hw dj
  obtain ⟨dh, eh⟩ := read_density (P := P) neg rev env rd hs he (Y₁ x) hp dj hj
  have hloc : multiplier (I := I) neg rev env x = multiplier (I := I) neg rev env t := by
    unfold multiplier
    exact congrArg _ hlc
  have hder' : HasStrictDerivAt (fun x => exprValue I P (Function.update env "x" x) (coordinate neg rev)) yp x := by
    refine hder.congr_of_eventuallyEq ?_
    have hn := (denominator_diff neg rev env x).continuousAt.eventually_ne hd
    exact hn.mono fun z hz => (read_coordinate (P := P) neg rev env rd he z hz).2.symm
  have eyp : yp = (if rev then 2 * signRoot (I := I) neg * slope (I := I) neg env / D₁ x ^ 2
      else -2 * signRoot (I := I) neg * slope (I := I) neg env / D₁ x ^ 2) := by
    dsimp only [D₁] at *
    cases rev
    · exact hder.hasDerivAt.unique (hasStrictDerivAt_cubic_to_biquadratic_direct hd).hasDerivAt
    · exact hder.hasDerivAt.unique (hasStrictDerivAt_cubic_to_biquadratic_reciprocal hd).hasDerivAt
  rw [← eyp, ey, eh, source_value, ← hloc]
  exact ⟨⟨dy, hder', hder0⟩, ⟨dk, ek⟩, dh, hid⟩

end ReadChart

private theorem chart_real (neg rev : Bool) (suffix : String) :
    (chart neg rev suffix).HoldsOffAllCutsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  have main := substitution_chart neg rev L (SquareRootLaws.real E) (printed neg).body
    (fun η => (L.evalWithPowers_eq_exprValue_and_defined_iff η _).2.1)
    (fun η => (L.evalWithPowers_eq_exprValue_and_defined_iff η _).1) ?_
  · cases neg <;> exact ⟨isolated_denom _ rev L _, main⟩
  · intro env x hd hb hs hf
    have dr := ((read_source neg env x).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hf)).1
    rw [quartic_eq neg rev env hs hb hd]
    exact ⟨dr.1, div_nonneg dr.2 (by positivity)⟩

private theorem chart_thin (neg rev : Bool) (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" (printed neg).conditions (printed neg).body [quarticExpr neg rev (coordinate neg rev)] := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env => denom (I := I) neg rev env) ?_ ?_
  · intro env hc t _
    obtain ⟨_, _, hq, _, _, _⟩ := scalar_conditions L neg env hc
    cases rev
    · exact eventually_ne_zero_linear (1 + signRoot (I := I) neg) hq t
    · exact (eventually_ne_zero_linear (signRoot (I := I) neg - 1) (neg_ne_zero.mpr hq) t).mono
        fun z hz => by simpa [denom, slope, signRoot, sub_eq_add_neg] using hz
  · intro env hc t hd _ e hem
    obtain rfl : e = quarticExpr neg rev (coordinate neg rev) := List.mem_singleton.1 hem
    obtain ⟨rd, hs, hq, ha, _, he⟩ := scalar_conditions L neg env hc
    let σ := signRoot (I := I) neg
    let k := slope (I := I) neg env
    have s0 : σ ≠ 0 := by intro h; change σ ^ 2 = 3 at hs; norm_num [h] at hs
    have s2 : 2 - σ ≠ 0 := by
      intro h; change σ ^ 2 = 3 at hs; rw [← sub_eq_zero.mp h] at hs; norm_num at hs
    have w0 : 7 - 4 * σ ≠ 0 := by
      intro h
      have h' : 4 * σ = 7 := by linear_combination -h
      change σ ^ 2 = 3 at hs
      have := congrArg (fun v : ℂ => v ^ 2) h'
      have bad : (1 : ℂ) = 0 := by linear_combination 16 * hs - this
      exact one_ne_zero bad
    have scale : env "a" / (16 * σ * (2 - σ)) ≠ 0 :=
      div_ne_zero ha (mul_ne_zero (mul_ne_zero (by norm_num) s0) s2)
    have hp := (denominator_diff neg rev env t).continuousAt.eventually_ne hd
    have hy : ∀ᶠ z in 𝓝 t, ∃ w ≠ 0, HasDerivAt (y (I := I) neg rev env) w z := hp.mono fun z hz => by
      cases rev
      · exact ⟨_, div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) hq) (pow_ne_zero 2 hz),
          (hasStrictDerivAt_cubic_to_biquadratic_direct hz).hasDerivAt⟩
      · exact ⟨_, div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) hq) (pow_ne_zero 2 hz),
          (hasStrictDerivAt_cubic_to_biquadratic_reciprocal hz).hasDerivAt⟩
    have hy' : HasNonzeroDerivativeNear t (y (I := I) neg rev env) := by
      refine ⟨deriv (y (I := I) neg rev env), (hy.filter_mono nhdsWithin_le_nhds).mono ?_⟩
      intro z ⟨w, hw, hz⟩
      rw [hz.deriv]
      exact ⟨hz, hw⟩
    have dy : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ (y (I := I) neg rev env) z :=
      hy.mono fun _ ⟨_, _, hz⟩ => hz.differentiableAt
    have hy2 : HasNonzeroDerivativeNear t (fun z => y (I := I) neg rev env z ^ 2) := by
      simpa only [zero_mul, zero_add, one_mul] using
        hasNonzeroDerivativeNear_quadratic (b := 0) (c := 1) hy' dy (.inr one_ne_zero)
    have dy2 := dy.mono fun _ hz => hz.pow 2
    have hJ : HasNonzeroDerivativeNear t (quartic (I := I) neg rev env ∘ y (I := I) neg rev env) := by
      cases rev
      · have h := hasNonzeroDerivativeNear_quadratic (b := 1 - (7 - 4 * σ)) (c := -1) hy2 dy2 (.inr (by norm_num))
        refine ((h.const_add (7 - 4 * σ)).const_mul scale).congr fun z => ?_
        simp only [Function.comp_apply, quartic, Bool.false_eq_true, ite_false, zero_mul, zero_add]
        dsimp only [σ]
        ring
      · have h := hasNonzeroDerivativeNear_quadratic (b := 1 - (7 - 4 * σ)) (c := 7 - 4 * σ) hy2 dy2 (.inr w0)
        refine ((h.const_add (-1)).const_mul scale).congr fun z => ?_
        simp only [Function.comp_apply, quartic, ite_true, zero_mul, zero_add]
        dsimp only [σ]
        ring
    have data : ∀ᶠ z in 𝓝 t, TermIsDefined I P (Function.update env "x" z) (quarticExpr neg rev (coordinate neg rev)) ∧
        exprValue I P (Function.update env "x" z) (quarticExpr neg rev (coordinate neg rev)) =
          (quartic (I := I) neg rev env ∘ y (I := I) neg rev env) z := hp.mono fun z hz => by
      have hy := read_coordinate (P := P) neg rev env rd he z hz
      exact ⟨quartic_dom (P := P) neg rev env rd hs z _ hy.1, quartic_eval neg rev env z _ _ hy.2⟩
    refine ⟨data.mono fun _ hz => hz.1, ?_⟩
    obtain ⟨f', hf'⟩ := hJ
    refine ⟨f', ?_⟩
    filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 data), hf'] with z hdata hder
    exact ⟨hder.1.congr_of_eventuallyEq (hdata.mono fun _ h => h.2), hder.2⟩

private theorem chart_complex (neg rev : Bool) (suffix : String) :
    (chart neg rev suffix).HoldsOffAllCutsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let cuts := [quarticExpr neg rev (coordinate neg rev)]
  let F := undefinedOnBranchCutsOf (printed neg).body cuts
  have L := InterpretationLaws.complexWithHeads E
  have hF (η) (h : DefinedWithPowers I P η F) :=
    (definedWithPowers_undefinedOnBranchCutsOf_complex (printed neg).body cuts).1 h
  have main := substitution_chart neg rev L (SquareRootLaws.complex E) F
    (fun η h => (L.evalWithPowers_eq_exprValue_and_defined_iff η _).2.1 (hF η h).1)
    (fun η => (evalWithPowers_undefinedOnBranchCutsOf _ _).trans (L.evalWithPowers_eq_exprValue_and_defined_iff η _).1) ?_
  · cases neg <;> exact ⟨chart_thin _ rev E, isolated_denom _ rev L F, main⟩
  · intro env x hd hb hs hf
    have hcut := (hF _ hf).2 _ (List.mem_singleton_self _)
    have ey : exprValue I P (Function.update env "x" x) (coordinate neg rev) = y (I := I) neg rev env x := by
      cases neg <;> cases rev <;> read_chart <;>
        simp only [y, denom, slope, signRoot, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ite_true, ite_false, div_eq_mul_inv, sub_eq_add_neg]
    have ec := quartic_eval neg rev env x _ _ ey
    have slit := hcut.2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ec] at slit
    exact ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl slit⟩


private def witness {K : Type} [Field K] (neg : Bool) (r a : K) (key : String) : K :=
  if key = "a" then a else if key = "b" then a * (1 + (if neg then -r else r)) ^ 3
  else if key = "c" then -1 else 1

private theorem witness_conditions {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (neg : Bool) (rd : I.rootDefined 3 2) {a : 𝕜} (ha : a ≠ 0) :
    ∀ c ∈ (printed neg).conditions, ConditionHoldsWithPowers I P (witness neg (I.root 3 2) a) c := by
  have hr := L.root_sq 3 rd
  have hne (s : 𝕜) (hs : s ^ 2 = 3) : 1 + s ≠ 0 := by
    intro h; have : s = -1 := by linear_combination h
    norm_num [this] at hs
  have forbidden (s : 𝕜) (hs : s ^ 2 = 3) :
      a * (1 + s) ^ 3 * (-1) ^ 3 + -1 * 2 * (5 + -1 * 3 * s) * a * 1 ^ 3 ≠ 0 := by
    rw [slope_relation hs]
    convert (mul_ne_zero (by norm_num : (-20 : 𝕜) ≠ 0) ha) using 1; ring
  have hn : (-I.root 3 2) ^ 2 = 3 := by simpa only [neg_sq] using hr
  have ofList (cs : List Condition) (h : AllConditionsHold I P (witness neg (I.root 3 2) a) cs) :
      ∀ c ∈ cs, ConditionHoldsWithPowers I P (witness neg (I.root 3 2) a) c := by
    induction cs with
    | nil => simp
    | cons c cs ih => exact List.forall_mem_cons.2 ⟨(L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 h.1, ih h.2⟩
  refine ofList _ ?_
  cases neg <;> simp only [printed, Bool.false_eq_true, ite_true, ite_false,
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution] <;>
    read_derived <;> simp only [witness, String.reduceEq, ite_true, ite_false, Bool.false_eq_true] <;>
    refine ⟨by norm_num, ⟨rd, ?_⟩, ⟨rd, ?_⟩, one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
      one_ne_zero, ha, mul_ne_zero ha (pow_ne_zero 3 (hne _ (by assumption)))⟩
  · rw [slope_relation hr]; ring
  · exact forbidden _ hr
  · rw [slope_relation hn]; ring
  · simpa only [neg_mul, mul_neg, neg_neg, one_mul] using forbidden _ hn

private def point (rev : Bool) : ℝ := if rev then -1 else 0
private def witnessA (neg rev : Bool) : ℝ := if rev && !neg then -1 else 1

private theorem witness_rad_pos (neg rev : Bool) :
    let env := witness neg (Real.sqrt 3) (witnessA neg rev)
    0 < env "a" + env "b" * (point rev) ^ 3 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have lo : (3 : ℝ) / 2 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hn : (-Real.sqrt 3) ^ 2 = 3 := by simpa only [neg_sq] using hs
  cases neg <;> cases rev <;> norm_num [point, witnessA, witness, slope_relation hs, slope_relation hn] <;> linarith

private theorem witnessA_ne (neg rev : Bool) : witnessA neg rev ≠ 0 := by cases neg <;> cases rev <;> norm_num [witnessA]

private theorem witness_root_complex (E : HeadInterpretation ℂ) :
    (FieldInterpretation.complex.withHeadInterpretation E).root 3 2 = (Real.sqrt 3 : ℂ) := by
  change ComplexFunctions.sqrt 3 = _
  rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem witness_source {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (Q : SquareRootLaws I) (neg : Bool) (env : String → 𝕜) (t : 𝕜)
    (lc : env "c" + env "d" * t ≠ 0)
    (hr : ∀ᶠ x in 𝓝 t, I.rootDefined (env "a" + env "b" * x ^ 3) 2 ∧ env "a" + env "b" * x ^ 3 ≠ 0) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update env "x" x) (printed neg).body := by
  have h : ContinuousAt (fun x => env "c" + env "d" * x) t := by fun_prop
  filter_upwards [hr, h.eventually_ne lc] with x ⟨dr, r0⟩ h0
  exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((read_source neg env x).2
    ⟨dr, mul_ne_zero h0 (fun he => r0 (by rw [← Q.sq _ dr, he, zero_pow (by decide)]))⟩)

private theorem witness_real (neg rev : Bool) (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := witness neg (I.root 3 2) (witnessA neg rev)
    (∀ c ∈ (printed neg).conditions, ConditionHoldsWithPowers I P env c) ∧
    ∀ᶠ x in 𝓝 (point rev), DefinedWithPowers I P (Function.update env "x" x) (printed neg).body := by
  intro I P env
  have rd : I.rootDefined 3 2 := ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
  have L := InterpretationLaws.realWithHeads E
  refine ⟨witness_conditions L neg rd (witnessA_ne neg rev),
    witness_source L (SquareRootLaws.real E) neg env (point rev) ?_ ?_⟩
  · cases rev <;> norm_num [env, point, witness]
  · have h : ContinuousAt (fun x => env "a" + env "b" * x ^ 3) (point rev) := by fun_prop
    exact (h.eventually_const_lt (witness_rad_pos neg rev)).mono fun _ hz =>
      ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), hz.le⟩, hz.ne'⟩

private theorem witness_complex (neg rev : Bool) (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := witness neg (I.root 3 2) (witnessA neg rev : ℂ)
    (∀ c ∈ (printed neg).conditions, ConditionHoldsWithPowers I P env c) ∧
    ∀ᶠ x in 𝓝 (point rev : ℂ), DefinedWithPowers I P (Function.update env "x" x) (printed neg).body := by
  intro I P env
  have rd : I.rootDefined 3 2 := ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl (.inl (by norm_num))⟩
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨witness_conditions L neg rd (by exact_mod_cast witnessA_ne neg rev),
    witness_source L (SquareRootLaws.complex E) neg env (point rev : ℂ) ?_ ?_⟩
  · cases rev <;> norm_num [env, point, witness]
  · have h : ContinuousAt (fun x : ℂ => env "a" + env "b" * x ^ 3) (point rev : ℂ) := by fun_prop
    let en := witness neg (Real.sqrt 3) (witnessA neg rev)
    have eq (key : String) : env key = (en key : ℂ) := by
      have e : I.root 3 2 = (Real.sqrt 3 : ℂ) := witness_root_complex E
      unfold env en witness
      rw [e]
      split <;> [rfl; skip]
      split <;> [skip; (split <;> norm_num)]
      cases neg <;> simp [Bool.false_eq_true]
    have hs : env "a" + env "b" * (point rev : ℂ) ^ 3 ∈ Complex.slitPlane := by
      left
      rw [eq, eq]
      exact_mod_cast witness_rad_pos neg rev
    exact (h.eventually (Complex.isOpen_slitPlane.mem_nhds hs)).mono fun _ hz =>
      ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hz⟩, Complex.slitPlane_ne_zero hz⟩


private theorem refute_chart {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (neg : Bool) (a : 𝕜)
    (hc : ∀ c ∈ (printed neg).conditions, ConditionHoldsWithPowers I P (witness neg (I.root 3 2) a) c)
    (hf : ∀ᶠ x in 𝓝 (-1 : 𝕜), DefinedWithPowers I P (Function.update (witness neg (I.root 3 2) a) "x" x) (printed neg).body) :
    ¬ SubstitutionHoldsForAllExponents I P "x" (printed neg).conditions (printed neg).body
      (printed neg).result (printed neg).integrals (printed neg).substs := by
  intro h
  obtain ⟨hd, -⟩ := h _ hc (-1) hf
  let i := (printed neg).integrals.head!
  let g := (printed neg).substs.head!.2
  have hi : i ∈ (printed neg).integrals := by
    cases neg <;> exact List.mem_cons_self
  have hg : (printed neg).substs.lookup i.1 = some g := by cases neg <;> rfl
  have bad := (hd i hi).1.self_of_nhds g hg
  have hterm := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 bad
  cases neg <;> dsimp [g, printed, rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution] at hterm <;> read_derived at hterm
  · simp only [witness, String.reduceEq, ite_true, ite_false, Bool.false_eq_true, one_mul, inv_one, mul_neg_one,
      add_neg_cancel, ne_eq, not_true_eq_false, and_false] at hterm
    exact hterm.2.2 (by ring)
  · simp only [witness, String.reduceEq, ite_true, ite_false] at hterm
    exact hterm.2.2 (by ring)


private theorem refute_real (neg : Bool) : ¬ (printed neg).HoldsOffAllCutsWithHeads [] .real := by
  intro h
  let E : HeadInterpretation ℝ := .ofList []
  have hc := h.2 E (by simp [HeadInterpretation.Admits])
  obtain ⟨guards, body⟩ := witness_real neg true E
  exact refute_chart (InterpretationLaws.realWithHeads E) neg _ guards (by cases neg <;> exact body)
    (by cases neg <;> exact hc)

private theorem refute_complex (neg : Bool) : ¬ (printed neg).HoldsOffAllCutsWithHeads [] .complex := by
  intro h
  let E : HeadInterpretation ℂ := .ofList []
  have hc := h.2 E (by simp [HeadInterpretation.Admits])
  obtain ⟨guards, body⟩ := witness_complex neg true E
  exact refute_chart (InterpretationLaws.complexWithHeads E) neg _ guards (by simpa [point] using body)
    (by cases neg <;> exact hc)


private theorem refute_principal_complex (neg : Bool) : ¬(printed neg).HoldsForAllExponentsWithHeads [] .complex := by
  intro h
  let E : HeadInterpretation ℂ := .ofList []
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let env := witness neg (I.root 3 2) (witnessA neg true : ℂ)
  obtain ⟨guards, body⟩ := witness_complex neg true E
  have hs : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hK : (printed neg).ConstantsAreOffCuts E env := by
    cases neg <;> constants_off_cuts [printed, rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution, env, witness, String.reduceEq, witnessA, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_ofNat] <;>
      simp only [complex_sqrt_three, Complex.ofReal_re, Complex.ofReal_im, ne_eq, not_true_eq_false, or_false] <;>
      first | exact Or.inl hs | exact Or.inl (by positivity)
  let i := (printed neg).integrals.head!
  let g := (printed neg).substs.head!.2
  have hi : i ∈ (printed neg).integrals := by
    cases neg <;> exact List.mem_cons_self
  have hg : (printed neg).substs.lookup i.1 = some g := by cases neg <;> rfl
  have hr : (printed neg).shape = .antiderivSubst ∧ (printed neg).excluded = [] ∧ (printed neg).offCutComplex = [] := by
    cases neg <;> exact ⟨rfl, rfl, rfl⟩
  have hx : (printed neg).x = "x" := by cases neg <;> rfl
  have hf : ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers I (PowerExtension.complexWithHeads E)
      (Function.update env (printed neg).x x) (printed neg).body := by simpa [hx, env, I, point] using body
  have bad := (h.substitution_at hr (by simp [HeadInterpretation.Admits]) env hK guards (-1) hf i hi).1.self_of_nhds g hg
  rw [hx] at bad
  let L := InterpretationLaws.complexWithHeads E
  have hterm := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 bad
  cases neg <;> dsimp [g, printed, rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution,
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution] at hterm <;> read_derived at hterm
  · simp only [env, witness, String.reduceEq, ite_true, ite_false, Bool.false_eq_true, one_mul, inv_one, mul_neg_one,
      add_neg_cancel, ne_eq, not_true_eq_false, and_false] at hterm
    exact hterm.2.2 (by ring)
  · simp only [env, witness, String.reduceEq, ite_true, ite_false] at hterm
    exact hterm.2.2 (by ring)


private theorem witness_denom {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    (neg rev : Bool) (a : 𝕜) (hs : signRoot (I := I) neg ^ 2 = 3) :
    denom (I := I) neg rev (witness neg (I.root 3 2) a) (point rev : 𝕜) ≠ 0 := by
  let σ := signRoot (I := I) neg
  have h (v : 𝕜) : slope (I := I) neg (witness neg (I.root 3 2) v) = 1 + σ := by
    simp [slope, witness, σ]
  change σ ^ 2 = 3 at hs
  cases rev
  · have hd : denom (I := I) neg false (witness neg (I.root 3 2) a) (point false : 𝕜) = 1 + σ := by
      simp [denom, point, σ]
    rw [hd]
    intro hz
    have e : σ = -1 := by linear_combination hz
    norm_num [e] at hs
  · have hd : denom (I := I) neg true (witness neg (I.root 3 2) a) (point true : 𝕜) = 2 * σ := by
      simp only [denom, ite_true, point, RCLike.ofReal_neg, RCLike.ofReal_one, h, σ]
      ring
    rw [hd]
    refine mul_ne_zero two_ne_zero fun hz => ?_
    norm_num [hz] at hs

private theorem witness_chart_real (neg rev : Bool) (suffix : String) (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := witness neg (I.root 3 2) (witnessA neg rev)
    (∀ c ∈ (chart neg rev suffix).conditions, ConditionHoldsWithPowers I P env c) ∧
    ∀ᶠ x in 𝓝 (point rev), DefinedWithPowers I P (Function.update env "x" x)
      (undefinedAtZerosOf (chart neg rev suffix).body (chart neg rev suffix).excluded) := by
  intro I P env
  have L := InterpretationLaws.realWithHeads E
  obtain ⟨hc, hf⟩ := witness_real neg rev E
  obtain ⟨rd, hs, _, _, _, he⟩ := scalar_conditions L neg env (L.allConditionsHold_of_conditions hc)
  refine ⟨hc, ?_⟩
  have hn := (denominator_diff neg rev env (point rev)).continuousAt.eventually_ne
    (by simpa using witness_denom (I := I) neg rev (witnessA neg rev) hs)
  filter_upwards [hf, hn] with x hx hz
  obtain ⟨dv, ev⟩ := read_denom (P := P) neg rev env rd he x
  have eq := L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" x) (denomExpr neg rev)
  exact (definedWithPowers_excludedExpressionsNonzero I P _ _ [denomExpr neg rev]).2
    ⟨hx, List.forall_mem_singleton.2 ⟨eq.2.2 dv, (eq.1.trans ev).symm ▸ hz⟩⟩

private theorem witness_chart_complex (neg rev : Bool) (suffix : String) (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := witness neg (I.root 3 2) (witnessA neg rev : ℂ)
    (∀ c ∈ (chart neg rev suffix).conditions, ConditionHoldsWithPowers I P env c) ∧
    ∀ᶠ x in 𝓝 (point rev : ℂ), DefinedWithPowers I P (Function.update env "x" x)
      (undefinedAtZerosOf (undefinedOnBranchCutsOf (chart neg rev suffix).body (chart neg rev suffix).offCutComplex)
        (chart neg rev suffix).excluded) := by
  intro I P env
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨hc, hf⟩ := witness_complex neg rev E
  obtain ⟨rd, hs, _, _, hb, he⟩ := scalar_conditions L neg env (L.allConditionsHold_of_conditions hc)
  let t : ℂ := point rev
  let D₀ := denom (I := I) neg rev env
  let R₀ (x : ℂ) := env "a" + env "b" * x ^ 3
  have h0 : D₀ t ≠ 0 := witness_denom (I := I) neg rev (witnessA neg rev : ℂ) hs
  have hD := (denominator_diff (I := I) neg rev env t).continuousAt
  have hR : ContinuousAt R₀ t := by unfold R₀; fun_prop
  have hm := (hR.div (hD.pow 4) (pow_ne_zero 4 h0))
  let en := witness neg (Real.sqrt 3) (witnessA neg rev)
  have eq (key : String) : env key = (en key : ℂ) := by
    have e : I.root 3 2 = (Real.sqrt 3 : ℂ) := witness_root_complex E
    unfold env en witness
    rw [e]
    split <;> [rfl; skip]
    split <;> [skip; (split <;> norm_num)]
    cases neg <;> simp [Bool.false_eq_true]
  let Dr : ℝ := denom (I := FieldInterpretation.real.withHeadInterpretation (.ofList [])) neg rev en (point rev)
  have de : D₀ t = (Dr : ℂ) := by
    have e : I.root 3 2 = (Real.sqrt 3 : ℂ) := witness_root_complex E
    unfold D₀ Dr t denom slope signRoot
    change (if rev then (if neg then -I.root 3 2 else I.root 3 2) - 1 - _ else _ ) = _
    cases neg <;> cases rev <;> simp only [Bool.false_eq_true, ite_true, ite_false, e, eq] <;> push_cast <;> rfl
  have rn : R₀ t = ((en "a" + en "b" * point rev ^ 3 : ℝ) : ℂ) := by
    unfold R₀ t
    rw [eq, eq]
    push_cast
    rfl
  have hDr : Dr ≠ 0 := by intro h; exact h0 (by rw [de, h, Complex.ofReal_zero])
  have slit : R₀ t / D₀ t ^ 4 ∈ Complex.slitPlane := by
    left
    rw [rn, de, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos (witness_rad_pos neg rev) (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hDr) 2)
  refine ⟨hc, ?_⟩
  have hn := hD.eventually_ne h0
  filter_upwards [hf, hn, hm.eventually (Complex.isOpen_slitPlane.mem_nhds slit)] with x hx hd hj
  let ρ := Function.update env "x" x
  obtain ⟨dv, ev⟩ := read_denom (P := P) neg rev env rd he x
  obtain ⟨dy, ey⟩ := read_coordinate (P := P) neg rev env rd he x hd
  have eqD := L.evalWithPowers_eq_exprValue_and_defined_iff ρ (denomExpr neg rev)
  have eqJ := L.evalWithPowers_eq_exprValue_and_defined_iff ρ (quarticExpr neg rev (coordinate neg rev))
  change (R₀ x / D₀ x ^ 4) ∈ Complex.slitPlane at hj
  change ((env "a" + env "b" * x ^ 3) / denom (I := I) neg rev env x ^ 4) ∈ Complex.slitPlane at hj

  have hj' := (eqJ.1.trans ((quartic_eval neg rev env x _ _ ey).trans (quartic_eq neg rev env hs hb hd))).symm ▸ hj
  exact (definedWithPowers_excludedExpressionsNonzero I P ρ _ [denomExpr neg rev]).2
    ⟨(definedWithPowers_undefinedOnBranchCutsOf_complex _ [quarticExpr neg rev (coordinate neg rev)]).2
      ⟨hx, List.forall_mem_singleton.2 ⟨eqJ.2.2 (quartic_dom neg rev env rd hs x _ dy), hj'⟩⟩,
      List.forall_mem_singleton.2 ⟨eqD.2.2 dv, (eqD.1.trans ev).symm ▸ hd⟩⟩

end CubicToBiquadraticCharts

open CubicToBiquadraticCharts OSR.Calculus OSR.FractionalPower Filter Topology

def rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads : List HeadSemantics := []

/-- The printed chart has a pole at `x = -1` when `e = f = 1`, even though the source is defined nearby. -/
theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_not_holds_real :
    ¬ rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <|
  refute_real false

/-- The printed chart has a pole at `x = -1` when `e = f = 1`, even though the source is defined nearby. -/
theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_not_holds_off_all_cuts :
    ¬ rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsOffAllCutsWithHeads
      rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads .complex :=
  refute_complex false

/-- The coordinate has a pole at `x = -1`, irrespective of the values at constant cuts. -/
theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_not_holds_complex :
    ¬rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsForAllExponentsWithHeads rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads .complex :=
  refute_principal_complex false

/-- Keep the printed coordinate and put the quartic scale under one square root. -/
def rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic : CalculusRule :=
  CubicToBiquadraticCharts.chart false false "UnsplitQuartic"

def rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.heads : List HeadSemantics := []

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_holds_real :
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.heads .real := .of_off_all_cuts_real <|
  chart_real false false "UnsplitQuartic"

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_applies_real (E : HeadInterpretation ℝ) :
    let r := rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf r.body r.excluded) :=
  ⟨_, witness_chart_real false false "UnsplitQuartic" E⟩

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_holds_complex :
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.heads .complex := .of_off_all_cuts (by decide) <|
  chart_complex false false "UnsplitQuartic"

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 ↑(0 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded) :=
  ⟨_, witness_chart_complex false false "UnsplitQuartic" E⟩

/-- Use the reciprocal coordinate so the printed coordinate’s pole is covered. -/
def rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic : CalculusRule :=
  CubicToBiquadraticCharts.chart false true "ReciprocalUnsplitQuartic"

def rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.heads : List HeadSemantics := []

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_holds_real :
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.heads .real := .of_off_all_cuts_real <|
  chart_real false true "ReciprocalUnsplitQuartic"

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_applies_real (E : HeadInterpretation ℝ) :
    let r := rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf r.body r.excluded) :=
  ⟨_, witness_chart_real false true "ReciprocalUnsplitQuartic" E⟩

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_holds_complex :
    rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.heads .complex := .of_off_all_cuts (by decide) <|
  chart_complex false true "ReciprocalUnsplitQuartic"

theorem rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 ↑(-1 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded) :=
  ⟨_, witness_chart_complex false true "ReciprocalUnsplitQuartic" E⟩

def rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads : List HeadSemantics := []

/-- The printed chart has a pole at `x = -1` when `e = f = 1`, even though the source is defined nearby. -/
theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_not_holds_real :
    ¬ rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <|
  refute_real true

/-- The printed chart has a pole at `x = -1` when `e = f = 1`, even though the source is defined nearby. -/
theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_not_holds_off_all_cuts :
    ¬ rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsOffAllCutsWithHeads
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads .complex :=
  refute_complex true

/-- The coordinate has a pole at `x = -1`, irrespective of the values at constant cuts. -/
theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_not_holds_complex :
    ¬rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsForAllExponentsWithHeads rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.heads .complex :=
  refute_principal_complex true

/-- Keep the printed coordinate and put the quartic scale under one square root. -/
def rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic : CalculusRule :=
  CubicToBiquadraticCharts.chart true false "UnsplitQuartic"

def rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.heads : List HeadSemantics := []

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_holds_real :
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.heads .real := .of_off_all_cuts_real <|
  chart_real true false "UnsplitQuartic"

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_applies_real (E : HeadInterpretation ℝ) :
    let r := rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf r.body r.excluded) :=
  ⟨_, witness_chart_real true false "UnsplitQuartic" E⟩

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_holds_complex :
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic.heads .complex := .of_off_all_cuts (by decide) <|
  chart_complex true false "UnsplitQuartic"

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionUnsplitQuartic
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 ↑(0 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded) :=
  ⟨_, witness_chart_complex true false "UnsplitQuartic" E⟩

/-- Use the reciprocal coordinate so the printed coordinate’s pole is covered. -/
def rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic : CalculusRule :=
  CubicToBiquadraticCharts.chart true true "ReciprocalUnsplitQuartic"

def rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.heads : List HeadSemantics := []

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_holds_real :
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.heads .real := .of_off_all_cuts_real <|
  chart_real true true "ReciprocalUnsplitQuartic"

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_applies_real (E : HeadInterpretation ℝ) :
    let r := rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf r.body r.excluded) :=
  ⟨_, witness_chart_real true true "ReciprocalUnsplitQuartic" E⟩

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_holds_complex :
    rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic.heads .complex := .of_off_all_cuts (by decide) <|
  chart_complex true true "ReciprocalUnsplitQuartic"

theorem rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitutionReciprocalUnsplitQuartic
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 ↑(-1 : ℝ), DefinedWithPowers I P (Function.update env "x" x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded) :=
  ⟨_, witness_chart_complex true true "ReciprocalUnsplitQuartic" E⟩

end OSR.Rubi
