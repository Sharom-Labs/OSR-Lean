module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
import OSR.FractionalPower.WithExt
import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicLegendre
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.IntegerLiterals

@[expose] public section

namespace OSR.RubiExtension.Trinomials.CubicTerminals

open OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

inductive PoleCase where
  | minusOne | plusOne | negative | positive
  deriving DecidableEq

def add (a b : Expr) : Expr := .app2 .add a b
def mul (a b : Expr) : Expr := .app2 .mul a b
def div (a b : Expr) : Expr := mul a (.pow b (.int (-1)))
def neg (a : Expr) : Expr := mul (.int (-1)) a
def sub (a b : Expr) : Expr := add a (neg b)
def sq (a : Expr) : Expr := .pow a (.int 2)
def root (a : Expr) : Expr := .app2 .root a (.int 2)
def x : Expr := .var "x"
def k : Expr := .var "k"
def s : Expr := .var "s"
def θ : Expr := mul (.int 2) (.app1 .arctan x)
def phaseSin : Expr := .app1 .sin θ
def phaseCos : Expr := .app1 .cos θ
def radicand (j : Expr) : Expr := sub (.int 1) (mul j (sq phaseSin))
def radicalExpr : Expr := root (radicand k)
def sineOverRadical : Expr := div phaseSin radicalExpr
def firstKind : Expr := .head ⟨"rubi1", "EllipticF"⟩ (.args [θ, k])
def secondKind : Expr := .head ⟨"rubi1", "EllipticE"⟩ (.args [θ, k])
def thirdKind (n : Expr) : Expr := .head ⟨"rubi1", "EllipticPi"⟩ (.args [n, θ, k])
def oneMinusPole : Expr := sub (.int 1) s
def onePlusPole : Expr := add (.int 1) s
def negFourPole : Expr := mul (.int (-4)) s
def characteristic : Expr := div (sq onePlusPole) (mul (.int 4) s)
def ell : Expr := div oneMinusPole onePlusPole
def poleRadical : Expr := root (sub characteristic k)
def elementaryArg : Expr := mul poleRadical sineOverRadical
def reflectedRadicand : Expr := radicand (div k characteristic)
def lp : Expr := div (.app1 .ln (div (add (mul reflectedRadicand (sq (add (.int 1) elementaryArg))) (sq (add phaseCos (mul ell elementaryArg))))
  (add (sq (sub phaseCos (mul ell elementaryArg))) (mul reflectedRadicand (sq (sub (.int 1) elementaryArg)))))) (mul (.int 2) poleRadical)
def ep (j : Expr) : Expr := div (.app1 .arctan (mul (root j) sineOverRadical)) (root j)
def em (j : Expr) : Expr := div (.app1 .ln (.app1 .abs
  (div (add (.int 1) (mul (root (neg j)) sineOverRadical)) (sub (.int 1) (mul (root (neg j)) sineOverRadical)))))
    (mul (.int 2) (root (neg j)))

def kernelRadical : Expr := root (sub (sq (add (.int 1) (sq x))) (mul (mul (.int 4) k) (sq x)))
def poleBody : Expr := div (.int 2) (mul (sub (sq x) s) kernelRadical)
def structural (c : PoleCase) : List Condition := match c with
  | .minusOne => [.eq s (.int (-1)), .gt k (.int 0)]
  | .plusOne => [.eq s (.int 1)]
  | .negative => [.gt (.int 0) s, .ne s (.int (-1)), .gt k characteristic]
  | .positive => [.gt s (.int 0), .ne s (.int 1)]

def poleResult : PoleCase → Expr
  | .minusOne => div (add firstKind (ep k)) (.int 2)
  | .plusOne => div (neg (add firstKind (em (sub k (.int 1))))) (.int 2)
  | .negative => add (div (neg firstKind) onePlusPole)
    (div (mul (.int 2) (add (mul oneMinusPole (thirdKind characteristic)) (mul onePlusPole (ep (sub k characteristic))))) (mul onePlusPole negFourPole))
  | .positive => add (div (neg firstKind) onePlusPole)
    (div (mul (.int 2) (add (mul oneMinusPole (sub firstKind (thirdKind (div k characteristic)))) (mul onePlusPole lp))) (mul onePlusPole negFourPole))

def suffix : PoleCase → String
  | .minusOne => "MinusOne"
  | .plusOne => "PlusOne"
  | .negative => "Negative"
  | .positive => "Positive"

def poleRule (c : PoleCase) : CalculusRule where
  id := "integration.rubiExtension01_02_02_04CubicPole" ++ suffix c
  x := "x"
  shape := .antideriv
  body := poleBody
  result := poleResult c
  independent := ["k", "s"]
  conditions := .gt (.int 1) k :: structural c
  priority := 100000
  description := "Integrate the simple pole of the signed real Legendre chart"
  provenance := ⟨.derived, []⟩

def minusOneRule : CalculusRule := poleRule .minusOne
def plusOneRule : CalculusRule := poleRule .plusOne
def negativeRule : CalculusRule := poleRule .negative
def positiveRule : CalculusRule := poleRule .positive

/-- At the moduli furnished by the cubic chart, exactly one written
third-kind selector applies. All selectors have the same source body. -/
theorem pole_conditions_partition (E : HeadInterpretation ℝ) (env : String → ℝ)
    (hk : 0 < env "k") (hk₁ : env "k" < 1) (hs : env "s" ≠ 0) :
    ∃! c : PoleCase, ∀ h ∈ (poleRule c).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env h := by
  let law := PowerDerivativeLaws.realWithHeads E
  have invDomain (z : ℝ) : (PowerExtension.realWithHeads E).powDefined z (-1) ↔ z ≠ 0 :=
    ⟨law.ne_zero _ _, law.defined_neg_one⟩
  let admissible : PoleCase → Prop
    | .minusOne => env "s" = -1
    | .plusOne => env "s" = 1
    | .negative => env "s" < 0 ∧ env "s" ≠ -1
    | .positive => 0 < env "s" ∧ env "s" ≠ 1
  have selected (c : PoleCase) : (∀ h ∈ (poleRule c).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env h) ↔ admissible c := by
    cases c
    all_goals simp [admissible, poleRule, structural, k, s, characteristic, onePlusPole, add, mul, div, sq,
      law.pow_two, law.pow_neg_one, invDomain, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hk, hk₁]
    intro hp _
    refine ⟨⟨.inl ⟨2, intValue_real_two, by omega⟩, .inr hp.ne⟩, ?_⟩
    have hneg : (4 * env "s") < 0 := by linarith
    rw [← mul_inv_rev]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (inv_nonpos.mpr hneg.le)).trans_lt hk
  simp_rw [selected]
  by_cases hm : env "s" = -1
  · refine ⟨.minusOne, hm, fun c hc => ?_⟩
    cases c <;> simp_all [admissible] <;> norm_num at *
  by_cases hp : env "s" = 1
  · refine ⟨.plusOne, hp, fun c hc => ?_⟩
    cases c <;> simp_all [admissible, show ¬ ((1 : ℝ) < 0) by norm_num]
  rcases lt_or_gt_of_ne hs with hn | hg
  · refine ⟨.negative, ⟨hn, hm⟩, fun c hc => ?_⟩
    cases c <;> simp_all [admissible, not_lt_of_gt hn]
  · refine ⟨.positive, ⟨hg, hp⟩, fun c hc => ?_⟩
    cases c <;> simp_all [admissible, not_lt_of_gt hg]

noncomputable def poleHeads : List HeadSemantics := [ellipticF, ellipticPi]

private theorem chart_domain {k : ℝ} (hk : k < 1) (w : ℝ) :
    RealEllipticDomain (2 * Real.arctan w) k := realEllipticDomain_of_lt_one hk _

private theorem pi_domain {k n : ℝ} (hk : k < 1) (hn : n < 1) (w : ℝ) :
    RealEllipticPiDomain n (2 * Real.arctan w) k :=
  ⟨chart_domain hk w, (chart_domain hn w).pos.ne', fun h => (hn.ne h).elim⟩

private theorem log_factors {k w : ℝ} (hk : k < 1) (hw : w ^ 2 ≠ 1) :
    let v := Real.sqrt (1 - k) * CubicLegendre.sineRatio k (CubicLegendre.amplitude w)
    (1 + v) ≠ 0 ∧ (1 - v) ≠ 0 := by
  let θ := CubicLegendre.amplitude w
  let D := CubicLegendre.delta k θ
  let v := Real.sqrt (1 - k) * CubicLegendre.sineRatio k θ
  have hD : 0 < D := Real.sqrt_pos.2 (chart_domain hk w).pos
  have hc : Real.cos θ ≠ 0 := by
    rw [CubicLegendre.cos_amplitude]
    exact div_ne_zero (sub_ne_zero.2 hw.symm) (by positivity)
  have he : (1 + v) * (1 - v) = Real.cos θ ^ 2 / D ^ 2 := by
    calc
      _ = 1 - v ^ 2 := by ring
      _ = _ := by
        change 1 - (Real.sqrt (1 - k) * (Real.sin θ / D)) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - k)]
        field_simp [hD.ne']
        have hD' : D ^ 2 = 1 - k * Real.sin θ ^ 2 := Real.sq_sqrt (chart_domain hk w).pos.le
        linear_combination hD' - Real.sin_sq_add_cos_sq θ
  exact mul_ne_zero_iff.1 (he.symm ▸ div_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hD.ne'))

private theorem log_denominator {k n l θ : ℝ} (hk : k < 1) (hn : 1 < n) (hz : Real.cos θ ≠ l) :
    let v := Real.sqrt (n - k) * CubicLegendre.sineRatio k θ
    (Real.cos θ - l * v) ^ 2 + CubicLegendre.radicand (k / n) θ * (1 - v) ^ 2 ≠ 0 := by
  intro v
  by_cases hv : 1 - v = 0
  · have he : v = 1 := by linarith
    rw [he, mul_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    exact pow_ne_zero _ (sub_ne_zero.2 hz)
  · have hR : 0 < CubicLegendre.radicand (k / n) θ :=
      (realEllipticDomain_of_lt_one ((div_lt_one (by linarith)).2 (by linarith)) θ).pos
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hR (sq_pos_of_ne_zero hv))).ne'

private theorem cubic_pole_holds_real (c : PoleCase) :
    CalculusRule.HoldsForAllExponentsWithHeads poleHeads (poleRule c) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, poleHeads, ellipticF, ellipticPi], fun E hE env hc t ht => ?_⟩
  have hEF : E.Admits HeadSemantics.real [ellipticF] := fun h hh => hE h (by simp_all [poleHeads])
  have hEP : E.Admits HeadSemantics.real [ellipticPi] := fun h hh => hE h (by simp_all [poleHeads])
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hEF).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hEF).dom
  have hvP : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hEP n φ m).1
  have hdP : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ RealEllipticPiDomain n φ m :=
    fun n φ m => (ReadsPi.real hEP n φ m).2
  let law := PowerDerivativeLaws.realWithHeads E
  have invDomain (z : ℝ) : (PowerExtension.realWithHeads E).powDefined z (-1) ↔ z ≠ 0 :=
    ⟨law.ne_zero _ _, law.defined_neg_one⟩
  have hk0 := hc (.gt (.int 1) k) (by simp [poleRule])
  have hk : env "k" < 1 := by
    simpa [k, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] using hk0
  have hc' : ∀ h ∈ structural c, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env h := fun h hh => hc h (List.mem_cons_of_mem _ hh)
  simp [poleRule, poleBody, kernelRadical, sq, sub, neg, div, mul, add, x, k, s, root, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue_real_two,
    law.pow_two, law.pow_neg_one, invDomain, intValue?_neg_one_real, neg_one_mul, ← sub_eq_add_neg] at ht
  have ht' : ∀ᶠ w in 𝓝 t, w ^ 2 ≠ env "s" := ht.2.1.mono fun _ h => sub_ne_zero.1 h
  cases c
  all_goals simp [structural, k, s, characteristic, onePlusPole, add, mul, div, sq, law.pow_two, law.pow_neg_one,
    invDomain, ← div_eq_mul_inv, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc'
  all_goals simp [poleRule, poleBody, kernelRadical, poleResult, firstKind, thirdKind, radicalExpr, sineOverRadical, radicand, phaseSin, phaseCos, θ, k, s, x, ep, em, oneMinusPole, onePlusPole, negFourPole, characteristic,
    ell, poleRadical, elementaryArg, reflectedRadicand, lp, add, mul, div, neg, sub, sq, root, DefinedWithPowers, evalWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.args, hvF, hdF, hvP, hdP,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue_real_two, law.pow_two, law.pow_neg_one, invDomain, intValue?_neg_one_real, neg_one_mul, ← sub_eq_add_neg,
    -mul_inv_rev, -inv_div, -abs_mul, -abs_inv, ← div_eq_mul_inv]
  all_goals generalize env "k" = m at *
  all_goals generalize env "s" = p at *
  all_goals have hF : ∀ w, RealEllipticDomain (2 * Real.arctan w) m := chart_domain hk
  all_goals have hR : ∀ w, 0 < 1 - m * Real.sin (2 * Real.arctan w) ^ 2 := fun w => (hF w).pos
  all_goals have hRle : ∀ᶠ w in 𝓝 t, m * Real.sin (2 * Real.arctan w) ^ 2 ≤ 1 :=
    Filter.Eventually.of_forall fun w => sub_nonneg.1 (hR w).le
  all_goals have hRnz : ∀ᶠ w in 𝓝 t, Real.sqrt (1 - m * Real.sin (2 * Real.arctan w) ^ 2) ≠ 0 :=
    Filter.Eventually.of_forall fun w => (Real.sqrt_pos.2 (hR w)).ne'
  all_goals have hF' := (Filter.Eventually.of_forall hF : ∀ᶠ w in 𝓝 t, RealEllipticDomain (2 * Real.arctan w) m)
  case minusOne =>
    obtain ⟨rfl, hₘ⟩ := hc'
    exact ⟨by simp [hF', hRle, hRnz, hₘ.le, (Real.sqrt_pos.2 hₘ).ne'],
      CubicLegendre.amplitude_minusOne hₘ hk⟩
  case plusOne =>
    subst p
    have hL := ht'.mono fun _ hw => log_factors hk hw
    have hL₁ := hL.mono fun _ h => h.1
    have hL₂ := hL.mono fun _ h => h.2
    refine ⟨by simpa [hF', hRle, hRnz, hk.le, (Real.sqrt_pos.2 (sub_pos.2 hk)).ne',
      hL₁, hL₂, CubicLegendre.sineRatio, CubicLegendre.amplitude, CubicLegendre.delta, CubicLegendre.radicand] using
        And.intro hL₂ (And.intro hL₁ hL₂), ?_⟩
    simpa only [CubicLegendre.plusOne, CubicLegendre.elementaryNeg, CubicLegendre.sineRatio,
      CubicLegendre.delta, CubicLegendre.radicand, CubicLegendre.amplitude, Function.comp_def, CubicLegendre.radical,
      neg_sub, Real.log_abs, neg_add_rev, ← sub_eq_add_neg] using CubicLegendre.amplitude_plusOne hk ht'.self_of_nhds
  case negative =>
    obtain ⟨hp, hp₁, hₘ⟩ := hc'
    have hb : 1 + p ≠ 0 := by intro h; apply hp₁; linarith
    have hn : CubicLegendre.characteristic p < 0 := div_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) (by linarith)
    have hkN : CubicLegendre.characteristic p < m := by
      simpa only [CubicLegendre.characteristic, div_eq_mul_inv, mul_inv_rev] using hₘ.2
    have hmn : 0 < m - CubicLegendre.characteristic p := sub_pos.2 hkN
    have hPi := (Filter.Eventually.of_forall (pi_domain hk (hn.trans (by norm_num))) :
      ∀ᶠ w in 𝓝 t, RealEllipticPiDomain (CubicLegendre.characteristic p) (2 * Real.arctan w) m)
    have hnle := sub_nonneg.1 hmn.le
    have hnz := (Real.sqrt_pos.2 hmn).ne'
    simp only [CubicLegendre.characteristic] at hPi hnle hnz
    refine ⟨by simp [hF', hRle, hRnz, hb, hp.ne, hnle, hnz, hPi], ?_⟩
    simpa only [CubicLegendre.negative, CubicLegendre.elementaryPos, CubicLegendre.sineRatio,
      CubicLegendre.delta, CubicLegendre.radicand, CubicLegendre.amplitude, Function.comp_def, CubicLegendre.radical,
      CubicLegendre.characteristic, neg_mul, mul_neg, mul_assoc, div_neg, ← sub_eq_add_neg] using CubicLegendre.amplitude_negative hkN hk hp hp₁ (w := t)
  case positive =>
    obtain ⟨hp, hp₁⟩ := hc'
    have hb : 1 + p ≠ 0 := by linarith
    let n := CubicLegendre.characteristic p
    let l := (1 - p) / (1 + p)
    have hn : 1 < n := by
      have hh := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hp₁))
      exact (lt_div_iff₀ (show 0 < 4 * p by positivity)).2 (by nlinarith)
    have hmn : 0 < n - m := by linarith
    have hmN : m / n < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hPi := (Filter.Eventually.of_forall (pi_domain hk hmN) :
      ∀ᶠ w in 𝓝 t, RealEllipticPiDomain (m / n) (2 * Real.arctan w) m)
    have hz' : ∀ᶠ w in 𝓝 t, Real.cos (CubicLegendre.amplitude w) ≠ l := ht'.mono fun w hw he => by
      rw [CubicLegendre.cos_amplitude] at he
      have hd : (1 + w ^ 2 : ℝ) ≠ 0 := (show 0 < (1 + w ^ 2 : ℝ) by positivity).ne'
      dsimp only [l] at he
      field_simp [hb, hd] at he
      apply hw
      linear_combination -he / 2
    have hlog := hz'.mono fun _ hz => CubicLegendre.logArgument_pos hk hn hz
    have hden := hz'.mono fun _ hz => log_denominator hk hn hz
    refine ⟨?_, ?_⟩
    · have hnle := sub_nonneg.1 hmn.le
      have hnz := (Real.sqrt_pos.2 hmn).ne'
      have hn0 : n ≠ 0 := by linarith
      simp only [CubicLegendre.logArgument, CubicLegendre.radicand, CubicLegendre.sineRatio,
        CubicLegendre.delta, CubicLegendre.amplitude, l, n, CubicLegendre.characteristic] at hPi hlog hden hnle hnz hn0
      simp [hF', hRle, hRnz, hb, hp.ne', hPi, hlog, hden, hnle, hnz, hn0]
    · simpa only [CubicLegendre.positive, CubicLegendre.poleLog, CubicLegendre.logArgument,
        CubicLegendre.sineRatio, CubicLegendre.delta, CubicLegendre.radicand, CubicLegendre.amplitude,
        Function.comp_def, CubicLegendre.radical, CubicLegendre.characteristic, neg_mul, mul_neg, mul_assoc, div_neg, ← sub_eq_add_neg] using
          CubicLegendre.amplitude_positive hk hp hp₁ ht'.self_of_nhds

theorem minusOneRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads poleHeads minusOneRule .real :=
  cubic_pole_holds_real .minusOne

theorem plusOneRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads poleHeads plusOneRule .real :=
  cubic_pole_holds_real .plusOne

theorem negativeRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads poleHeads negativeRule .real :=
  cubic_pole_holds_real .negative

theorem positiveRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads poleHeads positiveRule .real :=
  cubic_pole_holds_real .positive

def baseRule (weighted : Bool) : CalculusRule where
  id := "integration.rubiExtension01_02_02_04Cubic" ++ (if weighted then "Second" else "First")
  x := "x"
  shape := .antideriv
  body := div (if weighted then mul (.int 2) (sq x) else .int 2) kernelRadical
  result := if weighted then sub (add (div (mul (mul (.int 2) phaseSin) radicalExpr) (add (.int 1) phaseCos)) firstKind)
    (mul (.int 2) secondKind) else firstKind
  independent := ["k"]
  conditions := [.gt (.int 1) k]
  priority := 100000
  description := "Integrate a polynomial moment of the signed real Legendre chart"
  provenance := ⟨.derived, []⟩

def firstRule : CalculusRule := baseRule false
def secondRule : CalculusRule := baseRule true

noncomputable def momentHeads : List HeadSemantics := [ellipticF, ellipticE]

private theorem cubic_moment_holds_real (weighted : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads momentHeads (baseRule weighted) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, momentHeads, ellipticF, ellipticE], fun E hE env hc t _ => ?_⟩
  have hEF : E.Admits HeadSemantics.real [ellipticF] := fun h hh => hE h (by simp_all [momentHeads])
  have hEE : E.Admits HeadSemantics.real [ellipticE] := fun h hh => hE h (by simp_all [momentHeads])
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hEF).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hEF).dom
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hEE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hEE).dom
  have hk0 := hc (.gt (.int 1) k) (by simp [baseRule])
  have hk : env "k" < 1 := by
    simpa [k, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] using hk0
  let law := PowerDerivativeLaws.realWithHeads E
  have invDomain (z : ℝ) : (PowerExtension.realWithHeads E).powDefined z (-1) ↔ z ≠ 0 :=
    ⟨law.ne_zero _ _, law.defined_neg_one⟩
  cases weighted
  all_goals simp [baseRule, kernelRadical, firstKind, secondKind, radicalExpr, radicand, phaseSin, phaseCos, θ, k, x, add, mul, div, neg, sub, sq, root,
    DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.args,
    hvF, hdF, hvE, hdE, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue_real_two, law.pow_two, law.pow_neg_one, invDomain, intValue?_neg_one_real, neg_one_mul,
    ← sub_eq_add_neg, -mul_inv_rev, -inv_div, ← div_eq_mul_inv]
  · exact ⟨Filter.Eventually.of_forall (chart_domain hk), CubicLegendre.amplitude_first hk⟩
  · have hF := Filter.Eventually.of_forall (chart_domain hk) (f := 𝓝 t)
    have hRle : ∀ᶠ w in 𝓝 t, env "k" * Real.sin (2 * Real.arctan w) ^ 2 ≤ 1 :=
      hF.mono fun _ hw => sub_nonneg.1 hw.pos.le
    have hz : ∀ᶠ w in 𝓝 t, 1 + Real.cos (2 * Real.arctan w) ≠ 0 :=
      Filter.Eventually.of_forall CubicLegendre.cos_amplitude_ne_neg_one
    exact ⟨by simp [hF, hRle, hz, RealEllipticEDomain, hk.le], CubicLegendre.amplitude_second hk⟩

theorem firstRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads momentHeads firstRule .real :=
  cubic_moment_holds_real false

theorem secondRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads momentHeads secondRule .real :=
  cubic_moment_holds_real true

end OSR.RubiExtension.Trinomials.CubicTerminals
