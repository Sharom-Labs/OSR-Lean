module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicReductionRule
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Signed real chart for a radical quotient with a simple pole -/

namespace OSR.RubiExtension.Trinomials.WrittenCubic.SignedUnweighted

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open WrittenConic (add mul div sub sq root x d e m p q binomial quartic)
open Real (sqrt)

open CubicChart CubicNormalization
def len : Expr := root (add (sq (sub r α)) (sq β))
def dir : Expr := div leading (absE leading)
def stretch : Expr := mul dir len
def gain : Expr := root (mul (absE leading) (mul (sq len) len))
def modulusExpr : Expr := div (sub (.int 1) (div (mul dir (sub r α)) len)) (.int 2)
def signedScaleExpr : Expr := root (div (sq e) (mul (absE d) len))
def signedMap : Expr := div (mul signedScaleExpr x) (root (binomial x))
def radicandExpr : Expr := sub (sq (add (.int 1) (sq x))) (mul (mul (.int 4) modulusExpr) (sq x))
def pole : Expr := div (neg r) stretch
def residual : Expr := div (.int 2) (mul (sub (sq x) pole) (root radicandExpr))
def prefactor : Expr := div (neg e) (mul (.int 2) gain)
def guards : List Condition := [.gt discriminant (.int 0), .ne d (.int 0), .ne e (.int 0),
  .eq q (div (.int 1) (.int 2)), .eq p (neg (div (.int 1) (.int 2)))]
def rule : CalculusRule where
  id := "integration.rubiExtension01_02_02_03SignedSimplePoleReal"
  shape := .antiderivSubst
  x := "x"
  body := WrittenConic.unweightedIntegrand x q
  result := mul prefactor (.var "I1")
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := guards
  integrals := [("I1", residual)]
  substs := [("I1", signedMap)]
  priority := 100000
  description := "Use the signed chart when the unweighted radical quotient has only a simple pole"
  provenance := ⟨.derived, []⟩
private theorem chart_data (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hΔ : env "b" ^ 2 < 4 * env "a" * env "c") (hd : env "d" ≠ 0) (he : env "e" ≠ 0)
    (hD : 0 < linear (env "d") (env "e") (t ^ 2))
    (hT : 0 < CubicNormalization.quad (env "a") (env "b") (env "c") (t ^ 2)) :
    let A := CubicNormalization.quad (env "a") (env "b") (env "c") (anchor (env "d") (env "e"))
    let C := -env "d" * A
    let R := env "e" / env "d"
    let B := CubicNormalization.center (env "a") (env "b") (env "c") (anchor (env "d") (env "e"))
    let H := height (env "a") (env "b") (env "c") (anchor (env "d") (env "e"))
    let w := signed (env "d") (env "e") R B H t
    Reads E (Function.update env "x" t) signedMap w ∧
    Reads E (Function.update env "x" w) residual
      (2 / ((w ^ 2 - (-R / (orientation C * distance R B H))) *
        CubicLegendre.radical (modulus C R B H) w)) ∧
    (∀ v : ℝ, Reads E (Function.update env "x" v) prefactor (-env "e" / (2 * scale C R B H))) := by
  intro A C R B H w
  have hc := leading_pos hΔ hT
  have hA : 0 < A := quad_pos hc hΔ _
  have hH : 0 < H := height_pos hc hΔ
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hA.ne'
  have hread (v : ℝ) :
      Reads E (Function.update env "x" v) len (distance R B H) ∧
      Reads E (Function.update env "x" v) leading C ∧
      Reads E (Function.update env "x" v) r R ∧
      Reads E (Function.update env "x" v) α B ∧ Reads E (Function.update env "x" v) β H := by
    obtain ⟨_, hr, hB, hH', hC'⟩ := read_coefficients (E := E) env v hc hΔ hd he
    exact ⟨((hr.subtr hB).square.plus hH'.square).radical (by positivity), hC', hr, hB, hH'⟩
  have hL : 0 < distance R B H := by unfold distance; positivity
  have zread (v : ℝ) : Reads E (Function.update env "x" v) x v := by
    simpa only [x, Function.update_self] using (Reads.var (E := E) (env := Function.update env "x" v) "x")
  constructor
  · have hs := ((parameter (E := E) env t "e" (by decide)).square.quotient
      ((parameter env t "d" (by decide)).absolute.times (hread t).1) (mul_ne_zero (abs_ne_zero.2 hd) hL.ne')).radical
      (div_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _) hL.le))
    exact (hs.times (zread t)).quotient ((read_linear env t).radical hD.le) (Real.sqrt_pos.2 hD).ne'
  constructor
  · obtain ⟨hLen, hLead, hR, hB, _⟩ := hread w
    let ρ := Function.update env "x" w
    have h1 : Reads E ρ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 1
    have h2 : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
    have h4 : Reads E ρ (.int 4) 4 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 4
    have hDir := hLead.quotient hLead.absolute (abs_ne_zero.2 hC)
    let Q := orientation C * distance R B H
    have hQ : Q ≠ 0 := mul_ne_zero (div_ne_zero hC (abs_ne_zero.2 hC)) hL.ne'
    have hs := hR.minus.quotient (hDir.times hLen) hQ
    have hAt : R + Q * w ^ 2 = reciprocal (env "d") (env "e") t := signed_coordinate hd hA hH.ne' hD
    have hPole : w ^ 2 - (-R / Q) ≠ 0 := by
      intro h
      have hEq : Q * (w ^ 2 - (-R / Q)) = reciprocal (env "d") (env "e") t := by
        rw [mul_sub, mul_div_cancel₀ _ hQ, ← hAt]
        ring
      have hne : reciprocal (env "d") (env "e") t ≠ 0 := div_ne_zero he hD.ne'
      exact hne (by simpa [h] using hEq.symm)
    have hMod := (h1.subtr ((hDir.times (hR.subtr hB)).quotient hLen hL.ne')).quotient h2 two_ne_zero
    have hRad : 0 < CubicLegendre.radical (modulus C R B H) w := radical_pos (modulus_range hC hH.ne').2
    have hRad' := (h1.plus (zread w).square).square.subtr ((h4.times hMod).times (zread w).square)
    have hRoot : Reads E ρ (root radicandExpr) (CubicLegendre.radical (modulus C R B H) w) :=
      hRad'.radical (Real.sqrt_pos.1 hRad).le
    exact h2.quotient (((zread w).square.subtr hs).times hRoot) (mul_ne_zero hPole hRad.ne')
  · intro v
    obtain ⟨hLen, hLead, _, _, _⟩ := hread v
    have hg : 0 < scale C R B H := by unfold scale; positivity
    have hGain : Reads E (Function.update env "x" v) gain (scale C R B H) := by
      unfold scale
      rw [pow_succ]
      exact (hLead.absolute.times (hLen.square.times hLen)).radical (by positivity)
    have h2 : Reads E (Function.update env "x" v) (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) 2
    exact (parameter env v "e" (by decide)).minus.quotient (h2.times hGain) (mul_ne_zero two_ne_zero hg.ne')
theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hg : env "b" ^ 2 < 4 * env "a" * env "c" ∧ env "d" ≠ 0 ∧ env "e" ≠ 0 ∧
      env "q" = 1 / 2 ∧ env "p" = -1 / 2 := by
    simp only [rule, guards, discriminant, a, b, c, d, e, q, p, neg, WrittenConic.sq, add, sub, mul, div] at hc
    read_rule at hc
    rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, sub_pos] at hc
    simpa only [div_eq_mul_inv, one_mul, Int.cast_neg, Int.cast_one, neg_one_mul, neg_div] using hc
  obtain ⟨hΔ, hd, he, hq, hp⟩ := hg
  have hj : env "q" + 1 / 2 = ((1 : ℤ) : ℝ) := by rw [hq]; norm_num
  have hk : env "p" + 1 / 2 = ((0 : ℤ) : ℝ) := by rw [hp]; norm_num
  let a₀ := env "a"
  let b₀ := env "b"
  let c₀ := env "c"
  let d₀ := env "d"
  let e₀ := env "e"
  let τ₀ := anchor d₀ e₀
  let C := -d₀ * CubicNormalization.quad a₀ b₀ c₀ τ₀
  let R := e₀ / d₀
  let B := CubicNormalization.center a₀ b₀ c₀ τ₀
  let H := height a₀ b₀ c₀ τ₀
  let w := signed d₀ e₀ R B H
  let D := fun v : ℝ => linear d₀ e₀ (v ^ 2)
  let T := fun v : ℝ => CubicNormalization.quad a₀ b₀ c₀ (v ^ 2)
  have data (v : ℝ) (hv : TermIsDefined (realField E) (realPowers E) (Function.update env "x" v)
      (WrittenConic.unweightedIntegrand x q)) : 0 < D v ∧ 0 < T v := by
    obtain ⟨hD, hT⟩ := (unweighted_source_reading E env v).1.mp hv
    exact ⟨source_positive E hD hj, source_positive E hT hk⟩
  obtain ⟨hD, hT⟩ := data t hF.self_of_nhds
  have hlead := leading_pos hΔ hT
  let w' := signedScale d₀ e₀ R B H * d₀ / (D t * sqrt (D t))
  have hw : HasStrictDerivAt w w' t := signed_strict_deriv hD
  have hw₀ : w' ≠ 0 := div_ne_zero
    (mul_ne_zero (signedScale_positive hd he (height_pos hlead hΔ).ne').ne' hd)
    (mul_ne_zero hD.ne' (Real.sqrt_pos.2 hD).ne')
  let Q := orientation C * distance R B H
  let G := scale C R B H
  let S := -R / Q
  let K := modulus C R B H
  let f₀ := -e₀ / (2 * G)
  have hβ : 0 < H := height_pos hlead hΔ
  have hA : 0 < CubicNormalization.quad a₀ b₀ c₀ τ₀ := quad_pos hlead hΔ _
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hA.ne'
  have hLen : 0 < distance R B H := by unfold distance; positivity
  have hQ : Q ≠ 0 := mul_ne_zero (div_ne_zero hC (abs_ne_zero.2 hC)) hLen.ne'
  have hG : 0 < G := by unfold G scale; positivity
  have hRad : 0 < CubicLegendre.radical K (w t) := radical_pos (modulus_range hC hβ.ne').2
  have hAt : R + Q * (w t) ^ 2 = reciprocal d₀ e₀ t := signed_coordinate hd hA hβ.ne' hD
  have hU : Q * ((w t) ^ 2 - S) = e₀ / D t := by
    change Q * ((w t) ^ 2 - (-R / Q)) = reciprocal d₀ e₀ t
    rw [mul_sub, mul_div_cancel₀ _ hQ, ← hAt]
    ring
  have hPole : (w t) ^ 2 - S ≠ 0 := by
    intro hz
    exact (div_ne_zero he hD.ne') (by simpa [hz] using hU.symm)
  refine ⟨w, w', f₀, hw.hasDerivAt, hF.mono fun v hv => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hvD, hvT⟩ := data v hv
    exact (chart_data E env v hΔ hd he hvD hvT).1.1
  · intro v
    simp only [rule, signedMap, signedScaleExpr, len, absE, r, α, β, leading, discriminant, τ, quad,
      binomial, x, a, b, c, d, e, neg, root, add, sub, mul, div, WrittenConic.sq]
    read_rule
    norm_num [w, R, B, H, τ₀, a₀, b₀, c₀, d₀, e₀, signed, signedScale, distance,
      CubicNormalization.center, height, anchor, CubicNormalization.quad, linear, div_eq_mul_inv,
      sub_eq_add_neg, Function.update]
    rfl
  · rw [← hw.map_nhds_eq hw₀]
    exact hF.mono fun v hv => let ⟨hvD, hvT⟩ := data v hv
      (chart_data E env v hΔ hd he hvD hvT).2.1.1
  · simp only [rule]
    rw [(unweighted_source_reading E env t).2, (chart_data E env t hΔ hd he hD hT).2.1.2]
    have h := source_half_orders (f := 1) (m := 0) (j := 0) hlead hΔ hD (by norm_num) hj hk
    simp only [Real.rpow_zero, one_mul, Int.mul_zero, zpow_zero, zpow_one, mul_one] at h
    rw [h]
    change D t / (sqrt (D t) * sqrt (T t)) =
      f₀ * (2 / (((w t) ^ 2 - S) * CubicLegendre.radical K (w t)) * w')
    have hKer : Q / G * (2 / CubicLegendre.radical K (w t)) * w' =
        -2 / (sqrt (D t) * sqrt (T t)) := signed_kernel hlead hΔ hd he hD
    have hFactor : f₀ * (2 / (((w t) ^ 2 - S) * CubicLegendre.radical K (w t)) * w') =
        (-D t / 2) * (Q / G * (2 / CubicLegendre.radical K (w t)) * w') := by
      have hU' := (eq_div_iff hD.ne').1 hU
      unfold f₀
      field_simp [hG.ne', hRad.ne', hPole]
      rw [← hU']
      ring
    rw [hFactor, hKer]
    ring
  · exact Filter.Eventually.of_forall fun v Z => by
      have h := (chart_data E env t hΔ hd he hD hT).2.2 v
      have hEq := h.2
      have hDef := h.1
      -- The coefficient contains no integration variable or residual value.
      simp only [rule, prefactor, gain, len, leading, r, α, β, τ, quad, discriminant, absE, neg, root,
        a, b, c, d, e, add, sub, mul, div, WrittenConic.sq] at hEq hDef ⊢
      read_rule at hEq hDef ⊢
      simpa only [true_and, and_true] using And.intro hDef (congrArg (fun z => z * Z "I1" (w v)) hEq)
end OSR.RubiExtension.Trinomials.WrittenCubic.SignedUnweighted
