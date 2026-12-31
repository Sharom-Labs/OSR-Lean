module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicReductionRule
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.RubiExtension.Trinomials.WrittenCubic

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open WrittenConic (add mul div sub sq root x)
open Real (sqrt)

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
