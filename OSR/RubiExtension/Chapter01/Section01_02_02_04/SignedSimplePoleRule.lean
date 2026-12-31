module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicReductionRule
public import OSR.RubiExtension.Chapter01.Section01_02_02_03.ConicRules
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicTerminals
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
def anchorQuad (literal : Bool) : Expr :=
  if literal then add a (mul c (sq τ)) else quad τ

def leadFor (literal : Bool) : Expr := mul (neg d) (anchorQuad literal)

def discriminantFor (literal : Bool) : Expr :=
  if literal then mul (mul (.int 4) a) c else discriminant

def centerFor (literal : Bool) : Expr :=
  if literal then div (neg (mul (mul (.int 2) c) τ)) (mul (.int 2) (anchorQuad literal)) else α

def heightFor (literal : Bool) : Expr :=
  div (root (discriminantFor literal)) (mul (.int 2) (anchorQuad literal))

def len (literal : Bool) : Expr := root (add (sq (sub r (centerFor literal))) (sq (heightFor literal)))
def dir (literal : Bool) : Expr := div (leadFor literal) (absE (leadFor literal))
def stretch (literal : Bool) : Expr := mul (dir literal) (len literal)
def gain (literal : Bool) : Expr := root (mul (absE (leadFor literal)) (mul (sq (len literal)) (len literal)))
def modulusExpr (literal : Bool) : Expr :=
  div (sub (.int 1) (div (mul (dir literal) (sub r (centerFor literal))) (len literal))) (.int 2)
def signedScaleExpr (literal : Bool) : Expr := root (div (sq e) (mul (absE d) (len literal)))
def signedMap (literal : Bool) : Expr := div (mul (signedScaleExpr literal) x) (root (binomial x))
def radicandExpr (literal : Bool) : Expr :=
  sub (sq (add (.int 1) (sq x))) (mul (mul (.int 4) (modulusExpr literal)) (sq x))
def pole (literal : Bool) : Expr := div (neg r) (stretch literal)
def residual (literal : Bool) : Expr := div (.int 2) (mul (sub (sq x) (pole literal)) (root (radicandExpr literal)))
def prefactor (literal : Bool) : Expr := div (neg e) (mul (.int 2) (gain literal))
def guards (literal : Bool) : List Condition := [.gt (discriminantFor literal) (.int 0), .ne d (.int 0), .ne e (.int 0),
  .eq q (div (.int 1) (.int 2)), .eq p (neg (div (.int 1) (.int 2)))]
def ruleFor (literal : Bool) : CalculusRule where
  id := "integration.rubiExtension01_02_02_03" ++ (if literal then "SignedLiteralSimplePoleReal" else "SignedSimplePoleReal")
  shape := .antiderivSubst
  x := "x"
  body := WrittenConic.unweightedIntegrandFor literal x q
  result := mul (prefactor literal) (.var "I1")
  independent := if literal then ["a", "c", "d", "e", "p", "q"] else ["a", "b", "c", "d", "e", "p", "q"]
  conditions := guards literal
  integrals := [("I1", residual literal)]
  substs := [("I1", signedMap literal)]
  priority := 100000
  description := "Use the signed chart when the unweighted radical quotient has only a simple pole"
  provenance := ⟨.derived, []⟩

abbrev rule := ruleFor false
abbrev literalRule := ruleFor true

def middle (literal : Bool) (env : String → ℝ) : ℝ := if literal then 0 else env "b"

private theorem coefficients_for (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (v : ℝ)
    (hc : 0 < env "c") (hΔ : middle literal env ^ 2 < 4 * env "a" * env "c")
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) :
    let ρ := Function.update env "x" v
    let τ₀ := anchor (env "d") (env "e")
    let a₀ := env "a"
    let b₀ := middle literal env
    let c₀ := env "c"
    Reads E ρ r (env "e" / env "d") ∧
      Reads E ρ (centerFor literal) (CubicNormalization.center a₀ b₀ c₀ τ₀) ∧
      Reads E ρ (heightFor literal) (height a₀ b₀ c₀ τ₀) ∧
      Reads E ρ (leadFor literal) (-env "d" * CubicNormalization.quad a₀ b₀ c₀ τ₀) := by
  dsimp only
  cases literal
  · exact (read_coefficients (E := E) env v hc hΔ hd he).2
  · let ρ := Function.update env "x" v
    let τ₀ := anchor (env "d") (env "e")
    let A := CubicNormalization.quad (env "a") 0 (env "c") τ₀
    have da := parameter (E := E) env v "d" (by decide)
    have ea := parameter (E := E) env v "e" (by decide)
    have ca := parameter (E := E) env v "c" (by decide)
    have aa := parameter (E := E) env v "a" (by decide)
    have two : Reads E ρ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 2
    have four : Reads E ρ (.int 4) 4 := by exact_mod_cast Reads.lit (E := E) (env := ρ) 4
    have ht : Reads E ρ τ τ₀ := da.minus.quotient ea he
    have hA : Reads E ρ (anchorQuad true) A := by
      simpa [A, τ₀, ρ, anchorQuad, a, c, CubicNormalization.quad] using aa.plus (ca.times ht.square)
    have hAp : 0 < A := quad_pos hc hΔ _
    have hm := mul_ne_zero two_ne_zero hAp.ne'
    have hB := (((two.times ca).times ht).minus).quotient (two.times hA) hm
    have hδ : 0 ≤ 4 * env "a" * env "c" := by simpa [middle] using hΔ.le
    have hH := (((four.times aa).times ca).radical hδ).quotient (two.times hA) hm
    exact ⟨ea.quotient da hd, by simpa [ρ, A, τ₀, a, c, centerFor, middle, CubicNormalization.center] using hB,
      by simpa [ρ, A, τ₀, a, c, heightFor, discriminantFor, middle, height] using hH, da.minus.times hA⟩

private theorem source_reading_for (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ) :
    let D := linear (env "d") (env "e") (t ^ 2)
    let T := CubicNormalization.quad (env "a") (middle literal env) (env "c") (t ^ 2)
    let F := WrittenConic.unweightedIntegrandFor literal x q
    (TermIsDefined (realField E) (realPowers E) (Function.update env "x" t) F ↔
      (realPowers E).powDefined D (env "q") ∧ (realPowers E).powDefined T (env "p")) ∧
    exprValue (realField E) (realPowers E) (Function.update env "x" t) F = D ^ env "q" * T ^ env "p" := by
  dsimp only
  cases literal
  · exact unweighted_source_reading E env t
  · simp only [WrittenConic.unweightedIntegrandFor, WrittenConic.literalQuartic, binomial, x, d, e, p, q,
      add, mul, WrittenConic.sq, ite_true]
    read_rule
    simp [linear, CubicNormalization.quad, middle, ← pow_mul, realWithHeads_pow]

private theorem chart_data (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hΔ : middle literal env ^ 2 < 4 * env "a" * env "c") (hd : env "d" ≠ 0) (he : env "e" ≠ 0)
    (hD : 0 < linear (env "d") (env "e") (t ^ 2))
    (hT : 0 < CubicNormalization.quad (env "a") (middle literal env) (env "c") (t ^ 2)) :
    let A := CubicNormalization.quad (env "a") (middle literal env) (env "c") (anchor (env "d") (env "e"))
    let C := -env "d" * A
    let R := env "e" / env "d"
    let B := CubicNormalization.center (env "a") (middle literal env) (env "c") (anchor (env "d") (env "e"))
    let H := height (env "a") (middle literal env) (env "c") (anchor (env "d") (env "e"))
    let w := signed (env "d") (env "e") R B H t
    let k := modulus C R B H
    let s := -R / (orientation C * distance R B H)
    Reads E (Function.update env "x" t) (signedMap literal) w ∧
    Reads E (Function.update env "x" w) (residual literal)
      (2 / ((w ^ 2 - s) * CubicLegendre.radical k w)) ∧
    (∀ v : ℝ, Reads E (Function.update env "x" v) (prefactor literal) (-env "e" / (2 * scale C R B H))) ∧
    Reads E (Function.update env "x" w) (modulusExpr literal) k ∧
    Reads E (Function.update env "x" w) (pole literal) s ∧ 0 < k ∧ k < 1 ∧ s ≠ 0 ∧ w ^ 2 - s ≠ 0 := by
  intro A C R B H w k s
  have hc := leading_pos hΔ hT
  have hA : 0 < A := quad_pos hc hΔ _
  have hH : 0 < H := height_pos hc hΔ
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) hA.ne'
  have hread (v : ℝ) :
      Reads E (Function.update env "x" v) (len literal) (distance R B H) ∧
      Reads E (Function.update env "x" v) (leadFor literal) C ∧
      Reads E (Function.update env "x" v) r R ∧
      Reads E (Function.update env "x" v) (centerFor literal) B ∧ Reads E (Function.update env "x" v) (heightFor literal) H := by
    obtain ⟨hr, hB, hH', hC'⟩ := coefficients_for literal E env v hc hΔ hd he
    exact ⟨((hr.subtr hB).square.plus hH'.square).radical (by positivity), hC', hr, hB, hH'⟩
  have hL : 0 < distance R B H := by unfold distance; positivity
  have zread (v : ℝ) : Reads E (Function.update env "x" v) x v := by
    simpa only [x, Function.update_self] using (Reads.var (E := E) (env := Function.update env "x" v) "x")
  constructor
  · have hs := ((parameter (E := E) env t "e" (by decide)).square.quotient
      ((parameter env t "d" (by decide)).absolute.times (hread t).1) (mul_ne_zero (abs_ne_zero.2 hd) hL.ne')).radical
      (div_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _) hL.le))
    exact (hs.times (zread t)).quotient ((read_linear env t).radical hD.le) (Real.sqrt_pos.2 hD).ne'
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
    have hRoot : Reads E ρ (root (radicandExpr literal)) (CubicLegendre.radical (modulus C R B H) w) :=
      hRad'.radical (Real.sqrt_pos.1 hRad).le
    refine ⟨h2.quotient (((zread w).square.subtr hs).times hRoot) (mul_ne_zero hPole hRad.ne'), ?_, ?_⟩
    · intro v
      obtain ⟨hLen, hLead, _, _, _⟩ := hread v
      have hg : 0 < scale C R B H := by unfold scale; positivity
      have hGain : Reads E (Function.update env "x" v) (gain literal) (scale C R B H) := by
        unfold scale
        rw [pow_succ]
        exact (hLead.absolute.times (hLen.square.times hLen)).radical (by positivity)
      have h2 : Reads E (Function.update env "x" v) (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) 2
      exact (parameter env v "e" (by decide)).minus.quotient (h2.times hGain) (mul_ne_zero two_ne_zero hg.ne')
    · have hk := modulus_range (r := R) (α := B) hC hH.ne'
      exact ⟨hMod, hs, hk.1, hk.2, div_ne_zero (neg_ne_zero.2 (div_ne_zero he hd)) hQ, hPole⟩

/-- The guards of both written signed-pole rows in coefficient form. -/
theorem conditions_iff (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) :
    AllConditionsHold (realField E) (realPowers E) env (ruleFor literal).conditions ↔
      middle literal env ^ 2 < 4 * env "a" * env "c" ∧ env "d" ≠ 0 ∧ env "e" ≠ 0 ∧
      env "q" = 1 / 2 ∧ env "p" = -1 / 2 := by
  cases literal <;> simp only [ruleFor, guards, discriminantFor, discriminant, a, b, c, d, e, q, p,
    neg, WrittenConic.sq, add, sub, mul, div, Bool.false_eq_true, ite_false, ite_true] <;>
    read_rule <;>
    simp [middle, realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, sub_pos, div_eq_mul_inv, neg_div]

theorem rule_for_holds_real (literal : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (ruleFor literal) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  obtain ⟨hΔ, hd, he, hq, hp⟩ := (conditions_iff literal E env).1 hc
  have hj : env "q" + 1 / 2 = ((1 : ℤ) : ℝ) := by rw [hq]; norm_num
  have hk : env "p" + 1 / 2 = ((0 : ℤ) : ℝ) := by rw [hp]; norm_num
  let a₀ := env "a"
  let b₀ := middle literal env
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
      (WrittenConic.unweightedIntegrandFor literal x q)) : 0 < D v ∧ 0 < T v := by
    obtain ⟨hD, hT⟩ := (source_reading_for literal E env v).1.mp hv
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
    exact (chart_data literal E env v hΔ hd he hvD hvT).1.1
  · intro v
    cases literal <;> simp only [ruleFor, signedMap, signedScaleExpr, len, absE, r, centerFor, heightFor,
      leadFor, anchorQuad, discriminantFor, α, β, leading, αFor, βFor, leadingFor, centerNum, quadFor, WrittenCubic.discriminantFor, discriminant, τ, quad, binomial, x, a, b, c, d, e,
      neg, root, add, sub, mul, div, WrittenConic.sq, Bool.false_eq_true, ite_false, ite_true] <;> read_rule <;>
      norm_num [w, R, B, H, τ₀, a₀, b₀, c₀, d₀, e₀, middle, signed, signedScale, distance,
        CubicNormalization.center, height, anchor, CubicNormalization.quad, linear, div_eq_mul_inv,
        sub_eq_add_neg, Function.update] <;> rfl
  · rw [← hw.map_nhds_eq hw₀]
    exact hF.mono fun v hv => let ⟨hvD, hvT⟩ := data v hv
      (chart_data literal E env v hΔ hd he hvD hvT).2.1.1
  · change exprValue _ _ (Function.update env "x" t) (WrittenConic.unweightedIntegrandFor literal x q) =
      f₀ * (exprValue _ _ (Function.update env "x" (w t)) (residual literal) * w')
    rw [(source_reading_for literal E env t).2, (chart_data literal E env t hΔ hd he hD hT).2.1.2]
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
      have h := (chart_data literal E env t hΔ hd he hD hT).2.2.1 v
      have hEq := h.2
      have hDef := h.1
      -- The coefficient contains no integration variable or residual value.
      cases literal <;>
        simp only [ruleFor, prefactor, gain, len, leadFor, centerFor, heightFor, anchorQuad, discriminantFor,
          leading, r, α, β, αFor, βFor, leadingFor, centerNum, quadFor, WrittenCubic.discriminantFor, τ, quad, discriminant, absE, neg, root, a, b, c, d, e, add, sub, mul, div,
          WrittenConic.sq, Bool.false_eq_true, ite_false, ite_true] at hEq hDef ⊢ <;>
        read_rule at hEq hDef ⊢ <;>
        simpa only [true_and, and_true] using And.intro hDef (congrArg (fun z => z * Z "I1" (w v)) hEq)

/-- The actual modulus and pole expressions emitted by the normalization
match the terminal body at the image point and satisfy exactly one of the
four written terminal guards. -/
theorem terminal_conditions (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ)
    (t : ℝ) (hc : AllConditionsHold (realField E) (realPowers E) env (ruleFor literal).conditions)
    (ht : TermIsDefined (realField E) (realPowers E) (Function.update env "x" t) (ruleFor literal).body) :
    ∃ w k s y : ℝ, Reads E (Function.update env "x" t) (signedMap literal) w ∧
      Reads E (Function.update env "x" w) (modulusExpr literal) k ∧
      Reads E (Function.update env "x" w) (pole literal) s ∧
      Reads E (Function.update env "x" w) (residual literal) y ∧
      let ρ := Function.update (Function.update env "s" s) "k" k
      Reads E (Function.update ρ "x" w) CubicTerminals.poleBody y ∧
      ∃! c : CubicTerminals.PoleCase, ∀ h ∈ (CubicTerminals.poleRule c).conditions,
        ConditionHoldsWithPowers (realField E) (realPowers E) ρ h := by
  obtain ⟨hΔ, hd, he, hq, hp⟩ := (conditions_iff literal E env).1 hc
  have hj : env "q" + 1 / 2 = ((1 : ℤ) : ℝ) := by rw [hq]; norm_num
  have hk : env "p" + 1 / 2 = ((0 : ℤ) : ℝ) := by rw [hp]; norm_num
  obtain ⟨hD, hT⟩ := (source_reading_for literal E env t).1.mp ht
  obtain ⟨hw, hy, _, hK, hS, hk₀, hk₁, hs, hpole⟩ :=
    chart_data literal E env t hΔ hd he (source_positive E hD hj) (source_positive E hT hk)
  refine ⟨_, _, _, _, hw, hK, hS, hy, ?_, ?_⟩
  · let τ₀ := anchor (env "d") (env "e")
    let R := env "e" / env "d"
    let B := center (env "a") (middle literal env) (env "c") τ₀
    let H := height (env "a") (middle literal env) (env "c") τ₀
    let C := -env "d" * CubicNormalization.quad (env "a") (middle literal env) (env "c") τ₀
    let k := modulus C R B H
    let s := -R / (orientation C * distance R B H)
    let w := signed (env "d") (env "e") R B H t
    let σ := Function.update (Function.update (Function.update env "s" s) "k" k) "x" w
    change Reads E σ _ _
    have rvar (key : String) : Reads E σ (.var key) (σ key) := Reads.var key
    have wx := rvar "x"
    have rk := rvar "k"
    have rs := rvar "s"
    simp only [σ, Function.update_self, Function.update_of_ne (by decide : "k" ≠ "x"),
      Function.update_of_ne (by decide : "s" ≠ "x"), Function.update_of_ne (by decide : "s" ≠ "k")] at wx rk rs
    have h1 : Reads E σ (.int 1) 1 := by exact_mod_cast Reads.lit (E := E) (env := σ) 1
    have h2 : Reads E σ (.int 2) 2 := by exact_mod_cast Reads.lit (E := E) (env := σ) 2
    have h4 : Reads E σ (.int 4) 4 := by exact_mod_cast Reads.lit (E := E) (env := σ) 4
    have hrad := radical_pos (w := w) hk₁
    have rad := ((h1.plus wx.square).square.subtr ((h4.times rk).times wx.square)).radical
      (Real.sqrt_pos.1 hrad).le
    exact h2.quotient ((wx.square.subtr rs).times rad) (mul_ne_zero hpole hrad.ne')
  · exact CubicTerminals.pole_conditions_partition E _ (by simpa using hk₀) (by simpa using hk₁)
      (by simpa [Function.update_of_ne (by decide : "s" ≠ "k")] using hs)

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real :=
  rule_for_holds_real false

theorem literal_rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] literalRule .real :=
  rule_for_holds_real true

end OSR.RubiExtension.Trinomials.WrittenCubic.SignedUnweighted
