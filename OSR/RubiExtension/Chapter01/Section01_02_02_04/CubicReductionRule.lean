module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicRules
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicNormalization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Written real normalization of two even radicals

This change of variable leaves a cubic radical with explicit linear and
quadratic branch factors for the shared reduction. The multiplier is the
local sign of the original real sheet.
-/
namespace OSR.RubiExtension.Trinomials.WrittenCubic

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open WrittenConic (add mul div sub sq root x d e m p q binomial quartic integrand)
open Real (sqrt)

def a : Expr := .var "a"
def b : Expr := .var "b"
def c : Expr := .var "c"
def f : Expr := .var "f"
def absE (a : Expr) : Expr := .app1 .abs a
def neg (a : Expr) : Expr := mul (.int (-1)) a
def quad (t : Expr) : Expr := add (add a (mul b t)) (mul c (sq t))
def quadFor (literal : Bool) (t : Expr) : Expr :=
  if literal then add a (mul c (sq t)) else quad t
private def linearCoeff (literal : Bool) (env : String → ℝ) : ℝ := if literal then 0 else env "b"

def discriminant : Expr := sub (mul (mul (.int 4) a) c) (sq b)
def discriminantFor (literal : Bool) : Expr := if literal then mul (mul (.int 4) a) c else discriminant
def τ : Expr := div (neg d) e
def leadingFor (literal : Bool) : Expr := mul (neg d) (quadFor literal τ)
def r : Expr := div e d
def centerNum (literal : Bool) : Expr :=
  if literal then mul (mul (.int 2) c) τ else add b (mul (mul (.int 2) c) τ)
def αFor (literal : Bool) : Expr := div (neg (centerNum literal)) (mul (.int 2) (quadFor literal τ))
def βFor (literal : Bool) : Expr :=
  div (root (discriminantFor literal)) (mul (.int 2) (quadFor literal τ))
abbrev α := αFor false
abbrev β := βFor false
abbrev leading := leadingFor false
def z : Expr := div e (binomial x)
def phase : Expr := div x (absE x)
def halfWeight : Expr := div m (.int 2)
def shift (v : Expr) : Expr := add v (div (.int 1) (.int 2))
def poleOrder : Expr := neg (add (add halfWeight (shift q)) (mul (.int 2) (shift p)))
def quadraticBranchFor (literal : Bool) : Expr := add (sq (sub x (αFor literal))) (sq (βFor literal))
def numeratorFor (literal : Bool) : Expr :=
  mul (mul (mul
    (div (mul (mul (neg (.pow (mul (sq f) τ) halfWeight)) (.pow e (shift q)))
      (.pow (quadFor literal τ) (shift p))) (.int 2))
    (.pow (sub x r) halfWeight)) (.pow (quadraticBranchFor literal) (shift p))) (.pow x poleOrder)
def radicalFor (literal : Bool) : Expr :=
  root (mul (mul (leadingFor literal) (sub x r)) (quadraticBranchFor literal))
def residualFor (literal : Bool) : Expr := div (numeratorFor literal) (radicalFor literal)
def conditionsFor (literal : Bool) : List Condition := [.gt (discriminantFor literal) (.int 0), .ne d (.int 0), .ne e (.int 0),
  .int halfWeight, .int (shift q), .int (shift p)]
abbrev conditions : List Condition := conditionsFor false
def ruleFor (literal : Bool) : CalculusRule where
  id := if literal then "integration.rubiExtension01_02_02_04ReciprocalLiteralCubicReal"
    else "integration.rubiExtension01_02_02_04ReciprocalCubicReal"
  shape := .antiderivSubst
  x := "x"
  body := WrittenConic.integrandFor literal x q
  result := mul phase (.var "I1")
  independent := if literal then ["a", "c", "d", "e", "f", "m", "p", "q"] else ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := conditionsFor literal
  integrals := [("I1", residualFor literal)]
  substs := [("I1", z)]
  priority := 100000
  description := "Expose the cubic and its whole quadratic branch factor before reduction"
  provenance := ⟨.derived, []⟩

abbrev rule := ruleFor false
abbrev literalRule := ruleFor true

noncomputable abbrev realField (E : HeadInterpretation ℝ) := FieldInterpretation.real.withHeadInterpretation E
noncomputable abbrev realPowers (E : HeadInterpretation ℝ) := PowerExtension.realWithHeads E

private theorem root_dom (E : HeadInterpretation ℝ) {v : ℝ} (hv : 0 ≤ v) : (realField E).rootDefined v 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), hv⟩

-- Small compositional certificates keep definedness of nested substitutions
-- separate from the field identities used to simplify their values.
def Reads (E : HeadInterpretation ℝ) (env : String → ℝ) (F : Expr) (v : ℝ) : Prop :=
  TermIsDefined (realField E) (realPowers E) env F ∧ exprValue (realField E) (realPowers E) env F = v

namespace Reads
variable {E : HeadInterpretation ℝ} {env : String → ℝ} {U V : Expr} {u v : ℝ}

theorem var (s : String) : Reads E env (.var s) (env s) := ⟨trivial, rfl⟩
theorem lit (n : ℤ) : Reads E env (.int n) n := ⟨trivial, rfl⟩

theorem plus (hU : Reads E env U u) (hV : Reads E env V v) : Reads E env (add U V) (u + v) :=
  ⟨⟨hU.1, hV.1⟩, congrArg₂ (· + ·) hU.2 hV.2⟩

theorem times (hU : Reads E env U u) (hV : Reads E env V v) : Reads E env (mul U V) (u * v) :=
  ⟨⟨hU.1, hV.1⟩, congrArg₂ (· * ·) hU.2 hV.2⟩

theorem minus (hU : Reads E env U u) : Reads E env (neg U) (-u) := by
  refine ⟨⟨trivial, hU.1⟩, ?_⟩
  change ((-1 : ℤ) : ℝ) * exprValue _ _ _ _ = _
  simp [hU.2]

theorem subtr (hU : Reads E env U u) (hV : Reads E env V v) : Reads E env (sub U V) (u - v) := by
  simpa only [sub, neg, sub_eq_add_neg] using hU.plus hV.minus

theorem quotient (hU : Reads E env U u) (hV : Reads E env V v) (hv : v ≠ 0) : Reads E env (div U V) (u / v) := by
  refine ⟨⟨hU.1, hV.1, fun _ => hV.2 ▸ hv⟩, ?_⟩
  change exprValue _ _ _ U * exprValue _ _ _ V ^ (-1 : ℤ) = _
  simp only [hU.2, hV.2, zpow_neg_one, div_eq_mul_inv]

private theorem powNat (hU : Reads E env U u) (n : ℕ) : Reads E env (.pow U (.int n)) (u ^ n) := by
  refine ⟨⟨hU.1, fun hn => False.elim (by omega)⟩, ?_⟩
  change exprValue _ _ _ U ^ (n : ℤ) = _
  rw [hU.2, zpow_natCast]

theorem square (hU : Reads E env U u) : Reads E env (WrittenConic.sq U) (u ^ 2) := hU.powNat 2

theorem radical (hU : Reads E env U u) (hu : 0 ≤ u) : Reads E env (root U) (sqrt u) := by
  refine ⟨⟨hU.1, trivial, hU.2 ▸ root_dom E hu⟩, ?_⟩
  change sqrt (exprValue _ _ _ U) = _
  rw [hU.2]

theorem absolute (hU : Reads E env U u) : Reads E env (absE U) |u| := by
  refine ⟨⟨hU.1, trivial⟩, ?_⟩
  change |exprValue _ _ _ U| = _
  rw [hU.2]

private theorem int_power {op : BinaryOperation} {B C : Expr} (hU : Reads E env U u) {n : ℤ}
    (hV : Reads E env (.app2 op B C) (n : ℝ)) (hu : u ≠ 0) : Reads E env (.pow U (.app2 op B C)) (u ^ n) := by
  have hpow := (InterpretationLaws.realWithHeads E).pow.int_defined u n hu
  refine ⟨⟨hU.1, hV.1, .inr ?_⟩, ?_⟩
  · rw [hU.2, hV.2]; exact hpow
  · change (realPowers E).pow (exprValue _ _ _ U) (exprValue _ _ _ _) = _
    rw [hU.2, hV.2, (InterpretationLaws.realWithHeads E).pow.pow_int]

private theorem var_power (hU : Reads E env U u) (s : String) {p : ℝ}
    (hs : Reads E env (.var s) p) (hp : (realPowers E).powDefined u p) : Reads E env (.pow U (.var s)) (u ^ p) := by
  refine ⟨⟨hU.1, hs.1, .inr ?_⟩, ?_⟩
  · rw [hU.2, hs.2]; exact hp
  · change (realPowers E).pow (exprValue _ _ _ U) (exprValue _ _ _ (.var s)) = _
    rw [hU.2, hs.2, realWithHeads_pow]

end Reads

section Coefficients
variable {E : HeadInterpretation ℝ} (env : String → ℝ) (v : ℝ)

local notation "ρ" => Function.update env "x" v
local notation "a₀" => env "a"
local notation "b₀" => env "b"
local notation "c₀" => env "c"
local notation "d₀" => env "d"
local notation "e₀" => env "e"
local notation "τ₀" => CubicNormalization.anchor d₀ e₀
local notation "C₀" => -d₀ * CubicNormalization.quad a₀ b₀ c₀ τ₀
local notation "r₀" => e₀ / d₀
local notation "α₀" => CubicNormalization.center a₀ b₀ c₀ τ₀
local notation "β₀" => CubicNormalization.height a₀ b₀ c₀ τ₀

theorem parameter (s : String) (hs : s ≠ "x") : Reads E ρ (.var s) (env s) := by
  simpa only [Function.update_of_ne hs] using (Reads.var (E := E) (env := ρ) s)

private theorem read_quad {t : ℝ} {U : Expr} (hU : Reads E ρ U t) :
    Reads E ρ (quad U) (CubicNormalization.quad a₀ b₀ c₀ t) :=
  ((parameter env v "a" (by decide)).plus ((parameter env v "b" (by decide)).times hU)).plus
    ((parameter env v "c" (by decide)).times hU.square)
theorem read_linear : Reads E ρ (binomial x) (CubicNormalization.linear d₀ e₀ (v ^ 2)) :=
  (parameter env v "d" (by decide)).plus <| (parameter env v "e" (by decide)).times <|
    (show Reads E ρ x v from by simpa only [x, Function.update_self] using (Reads.var (E := E) (env := ρ) "x")).square

private theorem read_coefficients_for (literal : Bool) (hc : 0 < c₀) (hΔ : (linearCoeff literal env) ^ 2 < 4 * a₀ * c₀) (hd : d₀ ≠ 0) (he : e₀ ≠ 0) :
    Reads E ρ τ τ₀ ∧ Reads E ρ r r₀ ∧
      Reads E ρ (αFor literal) (CubicNormalization.center a₀ (linearCoeff literal env) c₀ τ₀) ∧
      Reads E ρ (βFor literal) (CubicNormalization.height a₀ (linearCoeff literal env) c₀ τ₀) ∧
      Reads E ρ (leadingFor literal) (-d₀ * CubicNormalization.quad a₀ (linearCoeff literal env) c₀ τ₀) := by
  have da := parameter (E := E) env v "d" (by decide)
  have ea := parameter (E := E) env v "e" (by decide)
  have ba := parameter (E := E) env v "b" (by decide)
  have ca := parameter (E := E) env v "c" (by decide)
  have aa := parameter (E := E) env v "a" (by decide)
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have four : Reads E ρ (.int 4) 4 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 4
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  have ht : Reads E ρ τ τ₀ := da.minus.quotient ea he
  have hr : Reads E ρ r r₀ := ea.quotient da hd
  have hA : Reads E ρ (quadFor literal τ) (CubicNormalization.quad a₀ (linearCoeff literal env) c₀ τ₀) := by
    cases literal
    · exact read_quad env v ht
    · simpa [quadFor, a, c, linearCoeff, CubicNormalization.quad] using aa.plus (ca.times ht.square)
  have hs : Reads E ρ (centerNum literal) (linearCoeff literal env + (2 * c₀) * τ₀) := by
    cases literal
    · exact ba.plus ((two.times ca).times ht)
    · simpa [centerNum, c, linearCoeff] using (two.times ca).times ht
  have hAp := CubicNormalization.quad_pos hc hΔ τ₀
  have hm : 2 * CubicNormalization.quad a₀ (linearCoeff literal env) c₀ τ₀ ≠ 0 := mul_ne_zero two_ne_zero hAp.ne'
  have hα := hs.minus.quotient (two.times hA) hm
  have hδ : Reads E ρ (discriminantFor literal) (4 * a₀ * c₀ - (linearCoeff literal env) ^ 2) := by
    cases literal
    · exact ((four.times aa).times ca).subtr ba.square
    · simpa [discriminantFor, a, c, linearCoeff] using (four.times aa).times ca
  have hβ : Reads E ρ (βFor literal) _ := (hδ.radical (sub_nonneg.2 hΔ.le)).quotient (two.times hA) hm
  have hC : Reads E ρ (leadingFor literal) _ := da.minus.times hA
  exact ⟨ht, hr, hα, hβ, hC⟩

theorem read_coefficients (hc : 0 < c₀) (hΔ : b₀ ^ 2 < 4 * a₀ * c₀) (hd : d₀ ≠ 0) (he : e₀ ≠ 0) :
    Reads E ρ τ τ₀ ∧ Reads E ρ r r₀ ∧ Reads E ρ (αFor false) α₀ ∧ Reads E ρ (βFor false) β₀ ∧
      Reads E ρ (leadingFor false) C₀ := read_coefficients_for env v false hc hΔ hd he
end Coefficients

private theorem source_reading (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) :
    let B := env "f" * t
    let D := CubicNormalization.linear (env "d") (env "e") (t ^ 2)
    let T := CubicNormalization.quad (env "a") (linearCoeff literal env) (env "c") (t ^ 2)
    (TermIsDefined (realField E) (realPowers E) (Function.update env "x" t) (WrittenConic.integrandFor literal x q) ↔
      ((realPowers E).powDefined B (env "m") ∧ (realPowers E).powDefined D (env "q")) ∧ (realPowers E).powDefined T (env "p")) ∧
    exprValue (realField E) (realPowers E) (Function.update env "x" t) (WrittenConic.integrandFor literal x q) =
      B ^ env "m" * D ^ env "q" * T ^ env "p" := by
  cases literal <;>
  simp only [WrittenConic.integrandFor, WrittenConic.literalQuartic, integrand, binomial, quartic,
    x, d, e, m, p, q, add, mul, WrittenConic.sq, Bool.false_eq_true, ite_false, ite_true] <;> read_rule <;>
  simp only [CubicNormalization.linear, CubicNormalization.quad, linearCoeff, Bool.false_eq_true, ite_false, ite_true,
    zero_mul, add_zero, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide, realWithHeads_pow] <;> exact ⟨trivial, trivial⟩
theorem source_positive (E : HeadInterpretation ℝ) {v q : ℝ} {j : ℤ}
    (h : (realPowers E).powDefined v q) (hj : q + 1 / 2 = j) : 0 < v := by
  let L := InterpretationLaws.realWithHeads E
  have hr := L.root_of_half v q j h (by simpa only [one_div] using hj)
  exact lt_of_le_of_ne hr.2 (L.pow.ne_zero _ _ h).symm

private theorem conditions_reading (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ)
    (h : AllConditionsHold (realField E) (realPowers E) env (conditionsFor literal)) :
    linearCoeff literal env ^ 2 < 4 * env "a" * env "c" ∧ env "d" ≠ 0 ∧ env "e" ≠ 0 ∧
    (∃ j : ℤ, env "m" / 2 = j) ∧ (∃ k : ℤ, env "q" + 1 / 2 = k) ∧ (∃ l : ℤ, env "p" + 1 / 2 = l) := by
  cases literal <;>
    simp only [conditionsFor, discriminantFor, discriminant, Bool.false_eq_true, ite_false, ite_true,
      a, b, c, d, e, m, q, p, halfWeight, shift, WrittenConic.sq, add, sub, mul, div] at h <;> read_rule at h
  · rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, sub_pos] at h
    simpa only [linearCoeff, Bool.false_eq_true, ite_false, div_eq_mul_inv, one_mul] using h
  · rw [realWithHeads_lt] at h
    simpa only [linearCoeff, ite_true, zero_pow (by decide : 2 ≠ 0), div_eq_mul_inv, one_mul] using h
private theorem phase_near_real {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ v / |v| = t / |t| := by
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [Iio_mem_nhds h] with v hv
    have hv : v < 0 := hv
    simp [hv.ne, h.ne, abs_of_neg hv, abs_of_neg h]
  · filter_upwards [Ioi_mem_nhds h] with v hv
    have hv : 0 < v := hv
    simp [hv.ne', h.ne', abs_of_pos hv, abs_of_pos h]

private theorem chart_reading (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) {j k l : ℤ}
    (hΔ : linearCoeff literal env ^ 2 < 4 * env "a" * env "c") (hd : env "d" ≠ 0) (he : env "e" ≠ 0)
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k) (hl : env "p" + 1 / 2 = l)
    (ht₀ : t ≠ 0) (hf₀ : env "f" ≠ 0) :
    let D₀ := CubicNormalization.linear (env "d") (env "e") (t ^ 2)
    let T₀ := CubicNormalization.quad (env "a") (linearCoeff literal env) (env "c") (t ^ 2)
    let U₀ := CubicNormalization.reciprocal (env "d") (env "e") t
    0 < D₀ → 0 < T₀ →
    Reads E (Function.update env "x" U₀) (residualFor literal)
      ((-((env "f" ^ 2) ^ j) * (t ^ 2) ^ j * D₀ ^ k * T₀ ^ l / 2) /
        (U₀ ^ 2 * |t| * sqrt D₀ * sqrt T₀)) := by
  intro D₀ T₀ U₀ hD₀ hT₀
  let τ₀ := CubicNormalization.anchor (env "d") (env "e")
  let C₀ := -(env "d") * CubicNormalization.quad (env "a") (linearCoeff literal env) (env "c") τ₀
  let r₀ := env "e" / env "d"
  let α₀ := CubicNormalization.center (env "a") (linearCoeff literal env) (env "c") τ₀
  let β₀ := CubicNormalization.height (env "a") (linearCoeff literal env) (env "c") τ₀
  let ρ := Function.update env "x" U₀
  have hc₀ := CubicNormalization.leading_pos hΔ hT₀
  have hA₀ := CubicNormalization.quad_pos hc₀ hΔ τ₀
  have hb₀ : 0 < β₀ := CubicNormalization.height_pos hc₀ hΔ
  have hU₀ : U₀ ≠ 0 := div_ne_zero he hD₀.ne'
  obtain ⟨ht, hr, hα, hβ, hC⟩ := read_coefficients_for (E := E) env U₀ literal hc₀ hΔ hd he
  have hA : Reads E (Function.update env "x" U₀) (quadFor literal τ)
      (CubicNormalization.quad (env "a") (linearCoeff literal env) (env "c") τ₀) := by
    cases literal
    · exact read_quad env U₀ ht
    · simpa [quadFor, a, c, linearCoeff, CubicNormalization.quad] using
        (parameter env U₀ "a" (by decide)).plus ((parameter env U₀ "c" (by decide)).times
          ht.square)
  have hu : Reads E ρ x U₀ := by
    simpa only [ρ, x, Function.update_self] using (Reads.var (E := E) (env := ρ) "x")
  have hbackVal : τ₀ + 1 / U₀ = t ^ 2 := by
    unfold τ₀ U₀ CubicNormalization.anchor CubicNormalization.reciprocal
    change -env "d" / env "e" + 1 / (env "e" / D₀) = _
    field_simp [he, hD₀.ne']
    unfold D₀ CubicNormalization.linear
    ring
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  have hJ : Reads E ρ halfWeight (j : ℝ) := hj ▸ (parameter env U₀ "m" (by decide)).quotient two two_ne_zero
  have hK : Reads E ρ (shift q) (k : ℝ) := hk ▸ (parameter env U₀ "q" (by decide)).plus (one.quotient two two_ne_zero)
  have hP : Reads E ρ (shift p) (l : ℝ) := hl ▸ (parameter env U₀ "p" (by decide)).plus (one.quotient two two_ne_zero)
  have hfread := (parameter (E := E) env U₀ "f" (by decide)).square
  have hτ₀ : τ₀ ≠ 0 := div_ne_zero (neg_ne_zero.2 hd) he
  have hBranch : U₀ - r₀ ≠ 0 := by
    intro h
    apply pow_ne_zero 2 ht₀
    rw [← hbackVal, sub_eq_zero.1 h]
    unfold τ₀ r₀ CubicNormalization.anchor
    field_simp [he, hd]; ring
  have hQuadBranch : 0 < (U₀ - α₀) ^ 2 + β₀ ^ 2 := by positivity
  have hOrd : Reads E ρ poleOrder ((-(j + k + 2 * l) : ℤ) : ℝ) := by
    push_cast
    exact ((hJ.plus hK).plus (two.times hP)).minus
  have hE := parameter (E := E) env U₀ "e" (by decide)
  have hNum₀ : Reads E ρ (numeratorFor literal) (CubicNormalization.factoredNumerator (env "a") (linearCoeff literal env) (env "c")
      (env "d") (env "e") (env "f") j k l U₀) :=
    ((((((((hfread.times ht).int_power hJ (mul_ne_zero (pow_ne_zero _ hf₀) hτ₀)).minus.times
        (hE.int_power hK he)).times (hA.int_power hP hA₀.ne')).quotient two two_ne_zero).times
        ((hu.subtr hr).int_power hJ hBranch)).times
        (((hu.subtr hα).square.plus hβ.square).int_power hP hQuadBranch.ne')).times (hu.int_power hOrd hU₀))
  have hNum : Reads E ρ (numeratorFor literal) (-((env "f" ^ 2) ^ j) * (t ^ 2) ^ j * D₀ ^ k * T₀ ^ l / 2) := by
    rw [CubicNormalization.factored_numerator_eq hc₀ hΔ hd he hU₀,
      CubicNormalization.numerator_at_reciprocal he hD₀] at hNum₀
    simp only [zpow_mul, zpow_ofNat, mul_pow, mul_zpow, neg_mul] at hNum₀ ⊢
    exact hNum₀
  let Y := U₀ ^ 2 * |t| * sqrt D₀ * sqrt T₀
  have hY : 0 < Y := by positivity
  have hEq : Y ^ 2 = CubicChart.cubic C₀ r₀ α₀ β₀ U₀ := by
    dsimp only [Y]
    simp only [mul_pow, sq_abs]
    simpa only [mul_pow] using CubicNormalization.reciprocal_sheet_sq hc₀ hΔ hd he hD₀
  have hbase : Reads E ρ (mul (mul (leadingFor literal) (sub x r)) (quadraticBranchFor literal)) (Y ^ 2) :=
    hEq ▸ (hC.times (hu.subtr hr)).times ((hu.subtr hα).square.plus hβ.square)
  have hW : Reads E ρ (radicalFor literal) Y := (Real.sqrt_sq hY.le) ▸ hbase.radical (sq_nonneg Y)
  exact hNum.quotient hW hY.ne'
theorem rule_for_holds_real (literal : Bool) : CalculusRule.HoldsForAllExponentsWithHeads [] (ruleFor literal) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  obtain ⟨hΔ, hd, he, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩ := conditions_reading literal E env hc
  let D₀ := fun v : ℝ => CubicNormalization.linear (env "d") (env "e") (v ^ 2)
  let T₀ := fun v : ℝ => CubicNormalization.quad (env "a") (linearCoeff literal env) (env "c") (v ^ 2)
  let U := CubicNormalization.reciprocal (env "d") (env "e")
  have data (v : ℝ) (hv : TermIsDefined (realField E) (realPowers E) (Function.update env "x" v) (WrittenConic.integrandFor literal x q)) :
      0 < D₀ v ∧ 0 < T₀ v ∧ v ≠ 0 ∧ env "f" ≠ 0 := by
    obtain ⟨⟨hf, hD⟩, hT⟩ := (source_reading literal E env v).1.mp hv
    have hn := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hf)
    exact ⟨source_positive E hD hk, source_positive E hT hl, hn.2, hn.1⟩
  obtain ⟨hD, hT, ht, hf⟩ := data t hF.self_of_nhds
  have hD' : HasStrictDerivAt D₀ (env "e" * (2 * t)) t := by
    simpa [D₀, CubicNormalization.linear] using ((hasStrictDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
  let u' := -(env "e" ^ 2 * (2 * t)) / D₀ t ^ 2
  have hU : HasStrictDerivAt U u' t := by
    refine ((hasStrictDerivAt_const t (env "e")).fun_div hD' hD.ne').congr_deriv ?_
    dsimp only [u']
    ring
  have hU' : u' ≠ 0 := div_ne_zero (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ he) (mul_ne_zero two_ne_zero ht)))
    (pow_ne_zero _ hD.ne')
  have hnear : ∀ᶠ w in 𝓝 (U t), TermIsDefined (realField E) (realPowers E) (Function.update env "x" w) (residualFor literal) := by
    rw [← hU.map_nhds_eq hU']
    exact hF.mono fun v hv => let ⟨h₁, h₂, ht', hf'⟩ := data v hv
      (chart_reading literal E env v hΔ hd he hj hk hl ht' hf' h₁ h₂).1
  refine ⟨U, u', t / |t|, hU.hasDerivAt, ?_, ?_, hnear, ?_, ?_⟩
  · refine hF.mono fun v hv => ?_
    have hDv := (data v hv).1
    exact ((parameter (E := E) env v "e" (by decide)).quotient (read_linear env v) hDv.ne').1
  · intro v
    simp only [ruleFor, z, binomial, x, d, e, add, mul, div, WrittenConic.sq]
    read_rule
    change env "e" * (env "d" + env "e" * v ^ 2)⁻¹ = _
    rfl
  · change exprValue (realField E) (realPowers E) (Function.update env "x" t) (WrittenConic.integrandFor literal x q) =
      (t / |t|) * (exprValue (realField E) (realPowers E) (Function.update env "x" (U t)) (residualFor literal) * u')
    have hc₀ := CubicNormalization.leading_pos hΔ hT
    have hm : env "m" = 2 * (j : ℝ) := by linarith [(div_eq_iff two_ne_zero).1 hj]
    rw [(source_reading literal E env t).2, (chart_reading literal E env t hΔ hd he hj hk hl ht hf hD hT).2,
      CubicNormalization.source_half_orders hc₀ hΔ hD hm hk hl, zpow_mul, zpow_ofNat, mul_pow, mul_zpow]
    change _ = t / |t| * ((-((env "f" ^ 2) ^ j) * (t ^ 2) ^ j * D₀ t ^ k * T₀ t ^ l / 2) /
      ((env "e" / D₀ t) ^ 2 * |t| * sqrt (D₀ t) * sqrt (T₀ t)) * u')
    dsimp only [u']
    field_simp [he, hD.ne', (Real.sqrt_pos.2 hD).ne', (Real.sqrt_pos.2 hT).ne', abs_ne_zero.2 ht]
    simp only [sq_abs, D₀, T₀]
    apply (div_eq_iff (mul_ne_zero (Real.sqrt_pos.2 hD).ne' (Real.sqrt_pos.2 hT).ne')).2
    ring
  · filter_upwards [phase_near_real ht] with v hv Z
    change TermIsDefined (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (U v) else env s) "x" v)
        (mul phase (.var "I1")) ∧
      exprValue (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (U v) else env s) "x" v)
        (mul phase (.var "I1")) = _
    simp only [phase, div, mul, x, absE]
    read_rule
    change (True ∧ |v| ≠ 0) ∧ v * |v|⁻¹ * Z "I1" (U v) = _
    rw [← div_eq_mul_inv, hv.2]
    exact ⟨⟨trivial, abs_ne_zero.2 hv.1⟩, rfl⟩

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := rule_for_holds_real false

theorem literal_rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] literalRule .real := rule_for_holds_real true

namespace ZeroIntercept

def phase : Expr := div x (absE x)
def residualOrder : Expr := sub (add halfWeight (shift q)) (.int 1)

def residual : Expr := mul
  (div (mul (.pow (WrittenConic.sq f) halfWeight) (.pow e (shift q))) (mul (.int 2) (root e)))
  (mul (.pow x residualOrder) (.pow (quad x) p))

/-- Extract the square from the binomial with zero intercept and reduce
in `x²`. The multiplier is the sign of `x` on the local chart. -/
def rule : CalculusRule where
  id := "integration.rubiExtension01_02_02_04ZeroInterceptReal"
  shape := .antiderivSubst
  x := "x"
  body := integrand x q
  result := mul phase (.var "I1")
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq d (.int 0), .int halfWeight, .int (shift q)]
  integrals := [("I1", residual)]
  substs := [("I1", WrittenConic.sq x)]
  priority := 100000
  description := "Extract a monomial radical and reduce an even real weight to a quadratic in x squared"
  provenance := ⟨.derived, []⟩

private theorem residual_reading (E : HeadInterpretation ℝ) (env : String → ℝ) {v : ℝ} {j k : ℤ}
    (hv : v ≠ 0) (he : 0 < env "e") (hf : env "f" ≠ 0)
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k)
    (hp : (realPowers E).powDefined (CubicNormalization.quad (env "a") (env "b") (env "c") v) (env "p")) :
    Reads E (Function.update env "x" v) residual
      ((env "f" ^ 2) ^ j * v ^ j * (env "e" * v) ^ k *
        (CubicNormalization.quad (env "a") (env "b") (env "c") v) ^ env "p" / (2 * sqrt (env "e") * v)) := by
  let ρ := Function.update env "x" v
  have hv' : Reads E ρ x v := by
    simpa only [ρ, x, Function.update_self] using (Reads.var (E := E) (env := ρ) "x")
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  have he' := parameter (E := E) env v "e" (by decide)
  have hj' : Reads E ρ halfWeight (j : ℝ) := hj ▸ (parameter env v "m" (by decide)).quotient two two_ne_zero
  have hk' : Reads E ρ (shift q) (k : ℝ) := hk ▸ (parameter env v "q" (by decide)).plus (one.quotient two two_ne_zero)
  have hp' : Reads E ρ p (env "p") := parameter env v "p" (by decide)
  have hq' := read_quad env v hv'
  have hT : Reads E ρ (.pow (quad x) p)
      ((CubicNormalization.quad (env "a") (env "b") (env "c") v) ^ env "p") := by
    refine ⟨⟨hq'.1, hp'.1, .inr ?_⟩, ?_⟩
    · rw [hq'.2, hp'.2]; exact hp
    · change (realPowers E).pow (exprValue _ _ _ (quad x)) (exprValue _ _ _ p) = _
      rw [hq'.2, hp'.2, realWithHeads_pow]
  have hOrd : Reads E ρ residualOrder ((j + k - 1 : ℤ) : ℝ) := by
    push_cast
    exact (hj'.plus hk').subtr one
  have hRead : Reads E ρ residual _ := (((parameter (E := E) env v "f" (by decide)).square.int_power hj'
    (pow_ne_zero _ hf)).times (he'.int_power hk' he.ne') |>.quotient (two.times (he'.radical he.le))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 he).ne')).times ((hv'.int_power hOrd hv).times hT)
  refine ⟨hRead.1, hRead.2.trans ?_⟩
  simp only [zpow_sub₀ hv, zpow_add₀ hv, zpow_one, mul_zpow]
  ring

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  simp only [rule, d, halfWeight, shift, m, q, add, div, mul] at hc
  read_rule at hc
  obtain ⟨hd, ⟨j, hj₀⟩, ⟨k, hk₀⟩⟩ := hc
  have hj : env "m" / 2 = j := by simpa only [div_eq_mul_inv] using hj₀
  have hk : env "q" + 1 / 2 = k := by simpa only [div_eq_mul_inv, one_mul] using hk₀
  have hm : env "m" = ((2 * j : ℤ) : ℝ) := by
    push_cast
    linarith [(div_eq_iff two_ne_zero).1 hj]
  have data (v : ℝ) (hv : TermIsDefined (realField E) (realPowers E) (Function.update env "x" v) (integrand x q)) :
      (v ≠ 0 ∧ env "f" ≠ 0 ∧ 0 < env "e" ∧
        (realPowers E).powDefined (CubicNormalization.quad (env "a") (env "b") (env "c") (v ^ 2)) (env "p")) := by
    obtain ⟨⟨hF, hD⟩, hT⟩ := (source_reading false E env v).1.mp hv
    have hn := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF)
    have hp := source_positive E hD hk
    change 0 < CubicNormalization.linear (env "d") (env "e") (v ^ 2) at hp
    rw [CubicNormalization.linear, hd, zero_add] at hp
    exact ⟨hn.2, hn.1, pos_of_mul_pos_left hp (sq_nonneg _), hT⟩
  obtain ⟨ht, hf, he, hT⟩ := data t hF.self_of_nhds
  let y := fun v : ℝ => v ^ 2
  have hy : HasStrictDerivAt y (2 * t) t := by
    simpa [y] using (hasStrictDerivAt_id t).fun_pow 2
  have hy₀ : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
  have hnear : ∀ᶠ w in 𝓝 (y t), TermIsDefined (realField E) (realPowers E) (Function.update env "x" w) residual := by
    rw [← hy.map_nhds_eq hy₀]
    exact hF.mono fun v hv =>
      let ⟨h₁, h₂, h₃, h₄⟩ := data v hv
      (residual_reading E env (pow_ne_zero _ h₁) h₃ h₂ hj hk h₄).1
  refine ⟨y, 2 * t, t / |t|, hy.hasDerivAt, ?_, ?_, hnear, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => ⟨trivial, fun h => False.elim (by omega)⟩
  · intro v
    simp only [rule, WrittenConic.sq, x, exprValue, Function.update_self, zpow_ofNat, y]
  · change exprValue (realField E) (realPowers E) (Function.update env "x" t) (integrand x q) =
      (t / |t|) * (exprValue (realField E) (realPowers E) (Function.update env "x" (t ^ 2)) residual * (2 * t))
    rw [(show exprValue _ _ _ (integrand x q) = _ from (source_reading false E env t).2), (residual_reading E env (pow_ne_zero _ ht) he hf hj hk hT).2]
    have hpos : 0 < env "e" * t ^ 2 := mul_pos he (sq_pos_of_ne_zero ht)
    have hq : (env "e" * t ^ 2) ^ env "q" = (env "e" * t ^ 2) ^ k / sqrt (env "e" * t ^ 2) := by
      apply (eq_div_iff (Real.sqrt_pos.2 hpos).ne').2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, hk, Real.rpow_intCast]
    simp only [CubicNormalization.linear, hd, zero_add, linearCoeff, Bool.false_eq_true, ite_false, hm, Real.rpow_intCast, hq,
      Real.sqrt_mul he.le, Real.sqrt_sq_eq_abs, zpow_mul, zpow_ofNat, mul_pow, mul_zpow]
    field_simp [ht, abs_ne_zero.2 ht, (Real.sqrt_pos.2 he).ne']
  · filter_upwards [phase_near_real ht] with v hv Z
    change TermIsDefined (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (y v) else env s) "x" v)
        (mul phase (.var "I1")) ∧
      exprValue (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (y v) else env s) "x" v)
        (mul phase (.var "I1")) = _
    simp only [phase, div, mul, x, absE]
    read_rule
    change (True ∧ |v| ≠ 0) ∧ v * |v|⁻¹ * Z "I1" (y v) = _
    rw [← div_eq_mul_inv, hv.2]
    exact ⟨⟨trivial, abs_ne_zero.2 hv.1⟩, rfl⟩

end ZeroIntercept

theorem unweighted_source_reading (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) :
    let D := CubicNormalization.linear (env "d") (env "e") (t ^ 2)
    let T := CubicNormalization.quad (env "a") (env "b") (env "c") (t ^ 2)
    (TermIsDefined (realField E) (realPowers E) (Function.update env "x" t) (WrittenConic.unweightedIntegrand x q) ↔
      (realPowers E).powDefined D (env "q") ∧ (realPowers E).powDefined T (env "p")) ∧
    exprValue (realField E) (realPowers E) (Function.update env "x" t) (WrittenConic.unweightedIntegrand x q) =
      D ^ env "q" * T ^ env "p" := by
  simp only [WrittenConic.unweightedIntegrand, binomial, quartic, x, d, e, p, q, add, mul, WrittenConic.sq]
  read_rule
  simp only [CubicNormalization.linear, CubicNormalization.quad, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide, realWithHeads_pow]
  exact ⟨trivial, trivial⟩

namespace UnweightedZeroIntercept

def phase : Expr := div x (absE x)
def residualOrder : Expr := sub (shift q) (.int 1)

def residual : Expr := mul
  (div (.pow e (shift q)) (mul (.int 2) (root e)))
  (mul (.pow x residualOrder) (.pow (quad x) p))

/-- Extract the square from the binomial with zero intercept and reduce
in `x²`. The multiplier is the sign of `x` on the local chart. -/
def rule : CalculusRule where
  id := "integration.rubiExtension01_02_02_03ZeroInterceptReal"
  shape := .antiderivSubst
  x := "x"
  body := WrittenConic.unweightedIntegrand x q
  result := mul phase (.var "I1")
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq d (.int 0), .int (shift q)]
  integrals := [("I1", residual)]
  substs := [("I1", WrittenConic.sq x)]
  priority := 100000
  description := "Extract a monomial radical before reducing to a quadratic in x squared"
  provenance := ⟨.derived, []⟩

private theorem residual_reading (E : HeadInterpretation ℝ) (env : String → ℝ) {v : ℝ} {k : ℤ}
    (hv : v ≠ 0) (he : 0 < env "e")
    (hk : env "q" + 1 / 2 = k)
    (hp : (realPowers E).powDefined (CubicNormalization.quad (env "a") (env "b") (env "c") v) (env "p")) :
    Reads E (Function.update env "x" v) residual
      ((env "e" * v) ^ k *
        (CubicNormalization.quad (env "a") (env "b") (env "c") v) ^ env "p" / (2 * sqrt (env "e") * v)) := by
  let ρ := Function.update env "x" v
  have hv' : Reads E ρ x v := by
    simpa only [ρ, x, Function.update_self] using (Reads.var (E := E) (env := ρ) "x")
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  have he' := parameter (E := E) env v "e" (by decide)
  have hk' : Reads E ρ (shift q) (k : ℝ) := hk ▸ (parameter env v "q" (by decide)).plus (one.quotient two two_ne_zero)
  have hp' : Reads E ρ p (env "p") := parameter env v "p" (by decide)
  have hq' := read_quad env v hv'
  have hT : Reads E ρ (.pow (quad x) p)
      ((CubicNormalization.quad (env "a") (env "b") (env "c") v) ^ env "p") := by
    refine ⟨⟨hq'.1, hp'.1, .inr ?_⟩, ?_⟩
    · rw [hq'.2, hp'.2]; exact hp
    · change (realPowers E).pow (exprValue _ _ _ (quad x)) (exprValue _ _ _ p) = _
      rw [hq'.2, hp'.2, realWithHeads_pow]
  have hOrd : Reads E ρ residualOrder ((k - 1 : ℤ) : ℝ) := by
    push_cast
    exact hk'.subtr one
  have hRead : Reads E ρ residual _ := ((he'.int_power hk' he.ne').quotient (two.times (he'.radical he.le))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 he).ne')).times ((hv'.int_power hOrd hv).times hT)
  refine ⟨hRead.1, hRead.2.trans ?_⟩
  simp only [zpow_sub₀ hv, zpow_one, mul_zpow]
  ring

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  simp only [rule, d, shift, q, add, div, mul] at hc
  read_rule at hc
  obtain ⟨hd, ⟨k, hk₀⟩⟩ := hc
  have hk : env "q" + 1 / 2 = k := by simpa only [div_eq_mul_inv, one_mul] using hk₀
  have data (v : ℝ) (hv : TermIsDefined (realField E) (realPowers E) (Function.update env "x" v) (WrittenConic.unweightedIntegrand x q)) :
      (v ≠ 0 ∧ 0 < env "e" ∧
        (realPowers E).powDefined (CubicNormalization.quad (env "a") (env "b") (env "c") (v ^ 2)) (env "p")) := by
    obtain ⟨hD, hT⟩ := (unweighted_source_reading E env v).1.mp hv
    have hp := source_positive E hD hk
    change 0 < CubicNormalization.linear (env "d") (env "e") (v ^ 2) at hp
    rw [CubicNormalization.linear, hd, zero_add] at hp
    have hv₀ : v ≠ 0 := fun hz => hp.ne' (by simp [hz])
    exact ⟨hv₀, pos_of_mul_pos_left hp (sq_nonneg _), hT⟩
  obtain ⟨ht, he, hT⟩ := data t hF.self_of_nhds
  let y := fun v : ℝ => v ^ 2
  have hy : HasStrictDerivAt y (2 * t) t := by
    simpa [y] using (hasStrictDerivAt_id t).fun_pow 2
  have hy₀ : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
  have hnear : ∀ᶠ w in 𝓝 (y t), TermIsDefined (realField E) (realPowers E) (Function.update env "x" w) residual := by
    rw [← hy.map_nhds_eq hy₀]
    exact hF.mono fun v hv =>
      let ⟨h₁, h₂, h₃⟩ := data v hv
      (residual_reading E env (pow_ne_zero _ h₁) h₂ hk h₃).1
  refine ⟨y, 2 * t, t / |t|, hy.hasDerivAt, ?_, ?_, hnear, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => ⟨trivial, fun h => False.elim (by omega)⟩
  · intro v
    simp only [rule, WrittenConic.sq, x, exprValue, Function.update_self, zpow_ofNat, y]
  · change exprValue (realField E) (realPowers E) (Function.update env "x" t) (WrittenConic.unweightedIntegrand x q) =
      (t / |t|) * (exprValue (realField E) (realPowers E) (Function.update env "x" (t ^ 2)) residual * (2 * t))
    rw [(unweighted_source_reading E env t).2, (residual_reading E env (pow_ne_zero _ ht) he hk hT).2]
    have hpos : 0 < env "e" * t ^ 2 := mul_pos he (sq_pos_of_ne_zero ht)
    have hq : (env "e" * t ^ 2) ^ env "q" = (env "e" * t ^ 2) ^ k / sqrt (env "e" * t ^ 2) := by
      apply (eq_div_iff (Real.sqrt_pos.2 hpos).ne').2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, hk, Real.rpow_intCast]
    simp only [CubicNormalization.linear, hd, zero_add, Real.rpow_intCast, hq,
      Real.sqrt_mul he.le, Real.sqrt_sq_eq_abs]
    field_simp [ht, abs_ne_zero.2 ht, (Real.sqrt_pos.2 he).ne']
  · filter_upwards [phase_near_real ht] with v hv Z
    change TermIsDefined (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (y v) else env s) "x" v)
        (mul phase (.var "I1")) ∧
      exprValue (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (y v) else env s) "x" v)
        (mul phase (.var "I1")) = _
    simp only [phase, div, mul, x, absE]
    read_rule
    change (True ∧ |v| ≠ 0) ∧ v * |v|⁻¹ * Z "I1" (y v) = _
    rw [← div_eq_mul_inv, hv.2]
    exact ⟨⟨trivial, abs_ne_zero.2 hv.1⟩, rfl⟩

end UnweightedZeroIntercept

namespace ConstantBinomial

def al : Expr := div (neg b) (mul (.int 2) c)
def be : Expr := div (root discriminant) (mul (.int 2) c)
def branch : Expr := add (sq (sub x al)) (sq be)
def residual : Expr := div
  (mul (mul (mul (.pow (sq f) halfWeight) (.pow x halfWeight)) (.pow d q)) (.pow (quad x) (shift p)))
  (mul (.int 2) (root (mul (mul c x) branch)))

def rule : CalculusRule where
  id := "integration.rubiExtension01_02_02_04ConstantBinomialReal"
  shape := .antiderivSubst
  x := "x"
  body := integrand x q
  result := mul phase (.var "I1")
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq e (.int 0), .gt discriminant (.int 0), .int halfWeight, .int (shift p)]
  integrals := [("I1", residual)]
  substs := [("I1", sq x)]
  priority := 100000
  description := "Expose the real cubic with a branch at zero before shared reduction"
  provenance := ⟨.derived, []⟩

private theorem residual_read (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) {j l : ℤ}
    (hΔ : env "b" ^ 2 < 4 * env "a" * env "c") (hc : 0 < env "c")
    (hj : env "m" / 2 = j) (hl : env "p" + 1 / 2 = l) (ht : t ≠ 0) (hf : env "f" ≠ 0)
    (hd : (realPowers E).powDefined (env "d") (env "q")) :
    let T := CubicNormalization.quad (env "a") (env "b") (env "c") (t ^ 2)
    Reads E (Function.update env "x" (t ^ 2)) residual
      (((env "f" ^ 2) ^ j * (t ^ 2) ^ j * env "d" ^ env "q" * T ^ l) / (2 * (|t| * sqrt T))) := by
  intro T
  let u := t ^ 2
  let ρ := Function.update env "x" u
  have hu : Reads E ρ x u := by
    simpa only [ρ, x, Function.update_self] using (Reads.var (E := E) (env := ρ) "x")
  have hT := CubicNormalization.quad_pos hc hΔ u
  have hu' : u ≠ 0 := pow_ne_zero _ ht
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have four : Reads E ρ (.int 4) 4 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 4
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  have hj' : Reads E ρ halfWeight (j : ℝ) := hj ▸ (parameter env u "m" (by decide)).quotient two two_ne_zero
  have hl' : Reads E ρ (shift p) (l : ℝ) := hl ▸ (parameter env u "p" (by decide)).plus (one.quotient two two_ne_zero)
  have hc' := parameter (E := E) env u "c" (by decide)
  have hd' := parameter (E := E) env u "d" (by decide)
  have hdq := hd'.var_power "q" (parameter env u "q" (by decide)) hd
  let A := -env "b" / (2 * env "c")
  let B := sqrt (4 * env "a" * env "c" - env "b" ^ 2) / (2 * env "c")
  have den := mul_ne_zero two_ne_zero hc.ne'
  have ha : Reads E ρ al A := (parameter env u "b" (by decide)).minus.quotient (two.times hc') den
  have hΔ' : Reads E ρ discriminant (4 * env "a" * env "c" - env "b" ^ 2) :=
    ((four.times (parameter env u "a" (by decide))).times hc').subtr (parameter env u "b" (by decide)).square
  have hb : Reads E ρ be B := (hΔ'.radical (sub_nonneg.2 hΔ.le)).quotient (two.times hc') den
  have hbase := (hc'.times hu).times ((hu.subtr ha).square.plus hb.square)
  have heq : env "c" * u * ((u - A) ^ 2 + B ^ 2) = u * T := by
    dsimp only [A, B, T, CubicNormalization.quad]
    rw [div_pow (sqrt _), Real.sq_sqrt (sub_nonneg.2 hΔ.le)]
    change _ = u * (env "a" + env "b" * u + env "c" * u ^ 2)
    field_simp [hc.ne']
    ring
  have hrad : Reads E ρ (root (mul (mul c x) branch)) (|t| * sqrt T) := by
    have hbase' : Reads E ρ (mul (mul c x) branch) (u * T) := heq ▸ hbase
    simpa only [u, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs] using
      hbase'.radical (mul_nonneg (sq_nonneg t) hT.le)
  exact (((((parameter (E := E) env u "f" (by decide)).square.int_power hj' (pow_ne_zero _ hf)).times
    (hu.int_power hj' hu')).times hdq).times ((read_quad env u hu).int_power hl' hT.ne')).quotient
      (two.times hrad) (mul_ne_zero two_ne_zero (mul_ne_zero (abs_ne_zero.2 ht) (Real.sqrt_pos.2 hT).ne'))

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  simp only [rule, discriminant, a, b, c, e, m, p, halfWeight, shift, WrittenConic.sq, add, sub, mul, div] at hc
  read_rule at hc
  rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, sub_pos] at hc
  obtain ⟨he, hΔ, ⟨j, hj₀⟩, ⟨l, hl₀⟩⟩ := hc
  have hj : env "m" / 2 = j := by simpa only [div_eq_mul_inv] using hj₀
  have hl : env "p" + 1 / 2 = l := by simpa only [div_eq_mul_inv, one_mul] using hl₀
  let T := fun t : ℝ => CubicNormalization.quad (env "a") (env "b") (env "c") (t ^ 2)
  have data (v : ℝ) (h : TermIsDefined (realField E) (realPowers E) (Function.update env "x" v) (integrand x q)) :
      v ≠ 0 ∧ env "f" ≠ 0 ∧ 0 < T v ∧ (realPowers E).powDefined (env "d") (env "q") := by
    obtain ⟨⟨hf, hd⟩, hT⟩ := (source_reading false E env v).1.mp h
    have hn := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hf)
    exact ⟨hn.2, hn.1, source_positive E hT hl, by simpa [CubicNormalization.linear, he] using hd⟩
  obtain ⟨ht, hf, hT, hd⟩ := data t hF.self_of_nhds
  have hc₀ := CubicNormalization.leading_pos hΔ hT
  let y := fun v : ℝ => v ^ 2
  have hy : HasStrictDerivAt y (2 * t) t := by simpa [y] using (hasStrictDerivAt_id t).fun_pow 2
  have hnear : ∀ᶠ w in 𝓝 (y t), TermIsDefined (realField E) (realPowers E) (Function.update env "x" w) residual := by
    rw [← hy.map_nhds_eq (mul_ne_zero two_ne_zero ht)]
    exact hF.mono fun v hv => let ⟨ht', hf', _, hd'⟩ := data v hv
      (residual_read E env v hΔ hc₀ hj hl ht' hf' hd').1
  refine ⟨y, 2 * t, t / |t|, hy.hasDerivAt, ?_, ?_, hnear, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => ⟨trivial, fun h => False.elim (by omega)⟩
  · intro v
    simp only [rule, WrittenConic.sq, x, exprValue, Function.update_self, zpow_ofNat, y]
  · change exprValue (realField E) (realPowers E) (Function.update env "x" t) (integrand x q) =
      (t / |t|) * (exprValue (realField E) (realPowers E) (Function.update env "x" (t ^ 2)) residual * (2 * t))
    rw [(show exprValue _ _ _ (integrand x q) = _ from (source_reading false E env t).2), (residual_read E env t hΔ hc₀ hj hl ht hf hd).2]
    have hm : env "m" = ((2 * j : ℤ) : ℝ) := by push_cast; linarith [(div_eq_iff two_ne_zero).1 hj]
    have hhalf : T t ^ env "p" = T t ^ l / sqrt (T t) := by
      apply (eq_div_iff (Real.sqrt_pos.2 hT).ne').2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT, hl, Real.rpow_intCast]
    change (env "f" * t) ^ env "m" * CubicNormalization.linear (env "d") (env "e") (t ^ 2) ^ env "q" *
      T t ^ env "p" = _
    simp only [hm, Real.rpow_intCast, zpow_mul, zpow_ofNat, mul_pow, mul_zpow, CubicNormalization.linear,
      he, zero_mul, add_zero, hhalf]
    field_simp [ht, abs_ne_zero.2 ht, (Real.sqrt_pos.2 hT).ne']
    simp only [sq_abs, show CubicNormalization.quad (env "a") (env "b") (env "c") (t ^ 2) = T t from rfl]
    field_simp [(Real.sqrt_pos.2 hT).ne']
  · filter_upwards [phase_near_real ht] with v hv Z
    change TermIsDefined (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (y v) else env s) "x" v)
        (mul phase (.var "I1")) ∧
      exprValue (realField E) (realPowers E) (Function.update (fun s => if s ∈ ["I1"] then Z s (y v) else env s) "x" v)
        (mul phase (.var "I1")) = _
    simp only [phase, div, mul, x, absE]
    read_rule
    change (True ∧ |v| ≠ 0) ∧ v * |v|⁻¹ * Z "I1" (y v) = _
    rw [← div_eq_mul_inv, hv.2]
    exact ⟨⟨trivial, abs_ne_zero.2 hv.1⟩, rfl⟩

end ConstantBinomial

namespace Moments

/-! After cubic reduction, use linearity and center the linear moment at `r`.
The three substitutions send the resulting moments to the three terminal kernels. -/
inductive Kind where
  | first | centered | pole

def lead : Expr := .var "lead"
def branch : Expr := .var "r"
def center : Expr := .var "al"
def height : Expr := .var "be"
def pole : Expr := .var "v"
def len : Expr := root (add (sq (sub branch center)) (sq height))
def dir : Expr := div lead (absE lead)
def stretch : Expr := mul dir len
def gain : Expr := root (mul (absE lead) (mul (sq len) len))
def k : Expr := div (sub (.int 1) (div (mul dir (sub branch center)) len)) (.int 2)
def s : Expr := div (sub pole branch) stretch
def toChart : Expr := root (div (sub x branch) stretch)
def radicand : Expr := mul (mul lead (sub x branch)) (add (sq (sub x center)) (sq height))
def rad : Expr := root (sub (sq (add (.int 1) (sq x))) (mul (mul (.int 4) k) (sq x)))

def source : Kind → Expr
  | .first => div (.int 1) (root radicand)
  | .centered => div (sub x branch) (root radicand)
  | .pole => div (.int 1) (mul (sub x pole) (root radicand))

def target : Kind → Expr
  | .first => div (.int 2) rad
  | .centered => div (mul (.int 2) (sq x)) rad
  | .pole => div (.int 2) (mul (sub (sq x) s) rad)

def prefactor : Kind → Expr
  | .first => div stretch gain
  | .centered => div (sq stretch) gain
  | .pole => div (.int 1) gain

def suffix : Kind → String
  | .first => "First"
  | .centered => "Centered"
  | .pole => "Pole"

def rule (kind : Kind) : CalculusRule where
  id := "integration.rubiExtension01_02_02_04CubicChart" ++ suffix kind
  shape := .antiderivSubst
  x := "x"
  body := source kind
  result := mul (prefactor kind) (.var "I1")
  independent := ["lead", "r", "al", "be"] ++ (match kind with | .pole => ["v"] | _ => [])
  conditions := [.ne height (.int 0)] ++ (match kind with | .pole => [.ne pole branch] | _ => [])
  integrals := [("I1", target kind)]
  substs := [("I1", toChart)]
  priority := 100000
  description := "Put a reduced real cubic moment into the signed Legendre chart"
  provenance := ⟨.derived, []⟩

private theorem var_read (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) :
    Reads E (Function.update env "x" t) x t := by
  simpa only [x, Function.update_self] using (Reads.var (E := E) (env := Function.update env "x" t) "x")

private theorem root_read (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) :
    Reads E (Function.update env "x" t) radicand (CubicChart.cubic (env "lead") (env "r") (env "al") (env "be") t) :=
  (((parameter env t "lead" (by decide)).times ((var_read E env t).subtr (parameter env t "r" (by decide)))).times
    (((var_read E env t).subtr (parameter env t "al" (by decide))).square.plus
      (parameter env t "be" (by decide)).square))

private noncomputable def sourceValue (kind : Kind) (t r v Y : ℝ) : ℝ :=
  match kind with | .first => 1 / Y | .centered => (t - r) / Y | .pole => 1 / ((t - v) * Y)

private noncomputable def prefactorValue (kind : Kind) (Q G : ℝ) : ℝ :=
  match kind with | .first => Q / G | .centered => Q ^ 2 / G | .pole => 1 / G

private theorem source_read (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) (kind : Kind)
    (h : TermIsDefined (realField E) (realPowers E) (Function.update env "x" t) (source kind)) :
    let Y := sqrt (CubicChart.cubic (env "lead") (env "r") (env "al") (env "be") t)
    0 < CubicChart.cubic (env "lead") (env "r") (env "al") (env "be") t ∧
    (kind = .pole → t ≠ env "v") ∧
    exprValue (realField E) (realPowers E) (Function.update env "x" t) (source kind) = sourceValue kind t (env "r") (env "v") Y := by
  intro Y
  have hr := (root_read E env t).2
  cases kind <;> simp only [source, sourceValue, div, root, sub, x, pole, branch, mul, add] at h ⊢ <;> read_rule at h ⊢ <;>
    rw [hr] at h ⊢
  all_goals simp only [Function.update_self, Function.update_of_ne (show "r" ≠ "x" by decide),
    Function.update_of_ne (show "v" ≠ "x" by decide), neg_one_mul, ← sub_eq_add_neg, ← div_eq_mul_inv] at h ⊢
  · exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h.2)), by simp, rfl⟩
  · exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h.2)), by simp, rfl⟩
  · have hne := mul_ne_zero_iff.1 h.2
    exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne.2)), sub_ne_zero.1 hne.1, rfl⟩

private theorem coefficient_read (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hc : env "lead" ≠ 0) (hb : env "be" ≠ 0) :
    let Q := CubicChart.orientation (env "lead") * CubicChart.distance (env "r") (env "al") (env "be")
    let G := CubicChart.scale (env "lead") (env "r") (env "al") (env "be")
    let K := CubicChart.modulus (env "lead") (env "r") (env "al") (env "be")
    let ρ := Function.update env "x" t
    Reads E ρ stretch Q ∧ Reads E ρ gain G ∧ Reads E ρ k K ∧
      Q ≠ 0 ∧ 0 < G := by
  intro Q G K ρ
  have hd := parameter (E := E) env t "lead" (by decide)
  have hr := parameter (E := E) env t "r" (by decide)
  have ha := parameter (E := E) env t "al" (by decide)
  have hb' := parameter (E := E) env t "be" (by decide)
  have hdir := hd.quotient hd.absolute (abs_ne_zero.2 hc)
  let L := CubicChart.distance (env "r") (env "al") (env "be")
  have hL : 0 < L := by unfold L CubicChart.distance; positivity
  have hlen : Reads E ρ len L := ((hr.subtr ha).square.plus hb'.square).radical (by positivity)
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  refine ⟨hdir.times hlen, ?_, (one.subtr ((hdir.times (hr.subtr ha)).quotient hlen hL.ne')).quotient two two_ne_zero,
    mul_ne_zero (div_ne_zero hc (abs_ne_zero.2 hc)) hL.ne', ?_⟩
  · have hcube : Reads E ρ (mul (sq len) len) (L ^ 3) := by
      rw [pow_succ]
      exact hlen.square.times hlen
    exact (hd.absolute.times hcube).radical (by positivity)
  · exact Real.sqrt_pos.2 (mul_pos (abs_pos.2 hc) (pow_pos hL _))

private theorem chart_value (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) :
    exprValue (realField E) (realPowers E) (Function.update env "x" t) toChart =
      sqrt ((t - env "r") / (CubicChart.orientation (env "lead") *
        CubicChart.distance (env "r") (env "al") (env "be"))) := by
  simp only [toChart, stretch, dir, len, x, branch, center, height, lead, root, div, sub, add, mul, absE,
    WrittenConic.sq, CubicChart.orientation, CubicChart.distance]
  read_rule
  norm_num [Function.update, sub_eq_add_neg, div_eq_mul_inv]
  rfl

set_option maxHeartbeats 1400000 in
theorem rule_holds_real (kind : Kind) : CalculusRule.HoldsForAllExponentsWithHeads [] (rule kind) .real := by
  refine ⟨by cases kind <;> simp [rule, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  let c₀ := env "lead"
  let r₀ := env "r"
  let a₀ := env "al"
  let b₀ := env "be"
  let v₀ := env "v"
  let Q := CubicChart.orientation c₀ * CubicChart.distance r₀ a₀ b₀
  let G := CubicChart.scale c₀ r₀ a₀ b₀
  let K := CubicChart.modulus c₀ r₀ a₀ b₀
  let J := fun u : ℝ => sqrt ((u - r₀) / Q)
  let M := prefactorValue kind Q G
  have hb : b₀ ≠ 0 := by
    have hh : ConditionHolds (realField E) (realPowers E) env (.ne height (.int 0)) := hc.1
    simp only [height] at hh
    read_rule at hh
    exact hh
  refine ⟨M, J, chart_value E env, fun t hF => ?_⟩
  let w := J t
  obtain ⟨hP, hv, hsrc⟩ := source_read E env t kind hF.self_of_nhds
  have hC : c₀ ≠ 0 := fun he => by simp [CubicChart.cubic, show env "lead" = 0 from he] at hP
  obtain ⟨hpos, hw, hback, hY, hJ⟩ := CubicChart.inverse_chart hC hb hP
  obtain ⟨hQt, hGt, -, hQ, hG⟩ := coefficient_read E env t hC hb
  obtain ⟨hQw, -, hKw, -, -⟩ := coefficient_read E env w hC hb
  let ρ := Function.update env "x" w
  have hz : Reads E (Function.update env "x" t) toChart (J t) :=
    (((var_read E env t).subtr (parameter env t "r" (by decide))).quotient hQt hQ).radical hpos.le
  have hx := var_read E env w
  have one : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
  have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
  have four : Reads E ρ (.int 4) 4 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 4
  let R := CubicLegendre.radical K w
  have hR : 0 < R := CubicChart.radical_pos (CubicChart.modulus_range hC hb).2
  have hRad : Reads E ρ rad R :=
    ((one.plus hx.square).square.subtr ((four.times hKw).times hx.square)).radical (Real.sqrt_pos.1 hR).le
  have hback' : r₀ + Q * w ^ 2 = t := hback
  let s₀ := (v₀ - r₀) / Q
  have heq : Q * (w ^ 2 - s₀) = t - v₀ := by
    dsimp only [s₀]
    rw [mul_sub, mul_div_cancel₀ _ hQ, ← hback']
    ring
  have hq : Q ≠ 0 := hQ
  have hg : G ≠ 0 := hG.ne'
  have hw' : w ≠ 0 := hw.ne'
  have hY' : sqrt (CubicChart.cubic c₀ r₀ a₀ b₀ t) = G * w * R := hY
  refine ⟨1 / (2 * Q * w), hz.1, hJ, ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hQ) hw.ne')
  · cases kind with
    | first => exact (two.quotient hRad hR.ne').1
    | centered => exact ((two.times hx.square).quotient hRad hR.ne').1
    | pole =>
      have hs : Reads E ρ s s₀ :=
        (((parameter env w "v" (by decide)).subtr (parameter env w "r" (by decide))).quotient hQw hQ)
      have hn : w ^ 2 - s₀ ≠ 0 := fun h => sub_ne_zero.2 (hv rfl) (by rw [← heq, h, mul_zero])
      exact (two.quotient ((hx.square.subtr hs).times hRad) (mul_ne_zero hn hR.ne')).1
  · change exprValue (realField E) (realPowers E) (Function.update env "x" t) (source kind) =
      M * (exprValue (realField E) (realPowers E) ρ (target kind) * (1 / (2 * Q * w)))
    rw [hsrc]
    cases kind with
    | first =>
      rw [show exprValue (realField E) (realPowers E) ρ (target .first) = _ from (two.quotient hRad hR.ne').2]
      change 1 / sqrt (CubicChart.cubic c₀ r₀ a₀ b₀ t) = (Q / G) * ((2 / R) * (1 / (2 * Q * w)))
      rw [hY']
      field_simp [hq, hg, hw', hR.ne']
    | centered =>
      rw [show exprValue (realField E) (realPowers E) ρ (target .centered) = _ from ((two.times hx.square).quotient hRad hR.ne').2]
      change (t - r₀) / sqrt (CubicChart.cubic c₀ r₀ a₀ b₀ t) =
        (Q ^ 2 / G) * ((2 * w ^ 2 / R) * (1 / (2 * Q * w)))
      rw [hY', ← hback', add_sub_cancel_left]
      field_simp [hq, hg, hw', hR.ne']
    | pole =>
      have hs : Reads E ρ s s₀ :=
        (((parameter env w "v" (by decide)).subtr (parameter env w "r" (by decide))).quotient hQw hQ)
      have hn : w ^ 2 - s₀ ≠ 0 := fun h => sub_ne_zero.2 (hv rfl) (by rw [← heq, h, mul_zero])
      rw [show exprValue (realField E) (realPowers E) ρ (target .pole) = _ from
        (two.quotient ((hx.square.subtr hs).times hRad) (mul_ne_zero hn hR.ne')).2]
      change 1 / ((t - v₀) * sqrt (CubicChart.cubic c₀ r₀ a₀ b₀ t)) =
        (1 / G) * ((2 / ((w ^ 2 - s₀) * R)) * (1 / (2 * Q * w)))
      rw [hY', ← heq]
      field_simp [hq, hg, hw', hR.ne', hn]
  · intro z
    let env' := Function.update env "I1" z
    obtain ⟨hQ', hG', -, -, -⟩ := coefficient_read E env' t (by simpa [env'] using hC) (by simpa [env'] using hb)
    simp only [env', Function.update_of_ne (show "lead" ≠ "I1" by decide),
      Function.update_of_ne (show "r" ≠ "I1" by decide), Function.update_of_ne (show "al" ≠ "I1" by decide),
      Function.update_of_ne (show "be" ≠ "I1" by decide)] at hQ' hG'
    let ρ' := Function.update env' "x" t
    have one' : Reads E ρ' (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ') 1
    have hvar : Reads E ρ' (.var "I1") z := by
      simpa [ρ', env'] using Reads.var (E := E) (env := ρ') "I1"
    have hp : Reads E ρ' (prefactor kind) M := by
      cases kind
      · exact hQ'.quotient hG' hG.ne'
      · exact hQ'.square.quotient hG' hG.ne'
      · exact one'.quotient hG' hG.ne'
    exact hp.times hvar

theorem firstRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] (rule .first) .real :=
  rule_holds_real .first

theorem centered_rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] (rule .centered) .real :=
  rule_holds_real .centered

theorem poleRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] (rule .pole) .real :=
  rule_holds_real .pole

end Moments

end OSR.RubiExtension.Trinomials.WrittenCubic
