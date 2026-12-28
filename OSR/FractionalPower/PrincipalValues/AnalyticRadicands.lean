module

public import OSR.FractionalPower.PrincipalValues.Statement
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Radicands that are analytic in the bound variable

`Expr.isAnalyticIn x` holds for expressions of arithmetic, powers with constant exponent or constant base, and the
functions that are analytic where they have a value (all but `ln`, which has one on its cut).  Where such an expression has a value off its cuts, it is analytic in `x`
(`analyticAt_of_hasValueOffCuts`), and a radicand with a square root all around a point is off the cut there, or is `0`
all around it (`mem_slitPlane_or_eventually_eq_zero`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The functions that are analytic wherever they have a value; the inverse functions have none on their cuts. -/
def _root_.OSR.UnaryOperation.isAnalyticWhereDefined : UnaryOperation → Bool
  | .neg | .sin | .cos | .tan | .exp | .sinh | .cosh | .tanh | .coth | .sech | .csch | .cot | .sec | .csc
  | .arctan | .arctanh | .arcsin | .arccos | .arcsinh | .arccosh => true
  | _ => false

/-- The value is analytic in `x` where it exists off the cuts. -/
def _root_.OSR.Expr.isAnalyticIn (x : String) : Expr → Bool
  | .app1 o a => !a.varList.contains x || (o.isAnalyticWhereDefined && a.isAnalyticIn x)
  | .app2 .root a b => a.isAnalyticIn x && !b.varList.contains x
  | .app2 _ a b => a.isAnalyticIn x && b.isAnalyticIn x
  | .pow a p => a.isAnalyticIn x && p.isAnalyticIn x && (!a.varList.contains x || !p.varList.contains x)
  | .head s a => !(Expr.head s a).varList.contains x
  | .fn f a => !(Expr.fn f a).varList.contains x
  | .bind s y b a => !(Expr.bind s y b a).varList.contains x
  | .var _ | .int _ | .const _ | .nil | .cons _ _ => true

theorem mem_slitPlane_or_eventually_eq_zero {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t)
    (h : ∀ᶠ v in 𝓝 t, f v ∈ Complex.slitPlane ∨ f v = 0) : f t ∈ Complex.slitPlane ∨ ∀ᶠ v in 𝓝 t, f v = 0 := by
  refine h.self_of_nhds.imp id fun h0 => ?_
  rcases hf.eventually_constant_or_nhds_le_map_nhds with hc | hm
  · exact hc.mono fun v hv => hv.trans h0
  · have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Complex.slitPlane ∨ w = 0 := by
      have h1 : ∀ᶠ w in 𝓝 (f t), w ∈ Complex.slitPlane ∨ w = 0 := hm h
      rwa [h0] at h1
    have h2 : Tendsto (fun n : ℕ => -(((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this.neg
    obtain ⟨n, hn⟩ := (h2.eventually h1).exists
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases hn with hn | hn
    · rw [← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane] at hn
      linarith
    · rw [neg_eq_zero, Complex.ofReal_eq_zero] at hn
      exact absurd hn hp.ne'

private theorem varList_eq_nil_of_closed : ∀ e : Expr, e.closed = true → e.varList = []
  | .int _, _ | .const _, _ => rfl
  | .app1 _ a, h => varList_eq_nil_of_closed a h
  | .app2 _ a b, h | .pow a b, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    simp [Expr.varList, varList_eq_nil_of_closed a h.1, varList_eq_nil_of_closed b h.2]

section Analytic

variable (E : HeadInterpretation ℂ) {x : String} {V : List String}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem eval_eq_of_not_mem {env : String → ℂ} {e : Expr} (h : x ∉ e.varList) (v : ℂ) :
    evalWithPowers J Q (Function.update env x v) e = evalWithPowers J Q env e :=
  (value_and_domain_of_constant (V := .complex) (varying := [x]) e (fun n hn hx => h (List.mem_singleton.1 hx ▸ hn))
    fun n hn => Function.update_of_ne (fun he : n = x => h (he ▸ hn)) _ _).1.1

/-- A power with a constant exponent, off the cut or with an integer exponent. -/
theorem analyticAt_cpow_const {f : ℂ → ℂ} {t p : ℂ} (hf : AnalyticAt ℂ f t)
    (h : (∃ n : ℤ, p = n ∧ (n < 0 → f t ≠ 0)) ∨ f t ∈ Complex.slitPlane) : AnalyticAt ℂ (fun v => f v ^ p) t := by
  rcases h with ⟨n, rfl, h⟩ | h
  · simp only [Complex.cpow_intCast]
    rcases lt_or_ge n 0 with hn | hn
    · exact hf.zpow (h hn)
    · lift n to ℕ using hn
      simpa only [Int.cast_natCast, zpow_natCast] using hf.fun_pow n
  · exact hf.cpow analyticAt_const h

/-- The inverse functions are analytic where they have a value, off their cuts. -/
theorem analyticAt_inverse_function {o : UnaryOperation} {z : ℂ}
    (ho : o = .arctanh ∨ o = .arcsin ∨ o = .arccos ∨ o = .arcsinh ∨ o = .arccosh) (h : FieldInterpretation.complex.fnDefined o z) :
    AnalyticAt ℂ (FieldInterpretation.complex.fn o) z := by
  have ic := InverseFunctionDerivativeLaws.complex
  have root {w : ℂ} (hw : w ∈ Complex.slitPlane) : FieldInterpretation.complex.root w 2 ≠ 0 :=
    ic.root_ne_zero ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hw⟩ (Complex.slitPlane_ne_zero hw)
  have key (hopen : IsOpen {w | FieldInterpretation.complex.fnDefined o w})
      (hd : ∀ w, FieldInterpretation.complex.fnDefined o w → DifferentiableAt ℂ (FieldInterpretation.complex.fn o) w) :
      AnalyticAt ℂ (FieldInterpretation.complex.fn o) z :=
    DifferentiableOn.analyticAt (fun w hw => (hd w hw).differentiableWithinAt) (hopen.mem_nhds h)
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact key ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 + w)).inter
      (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 - w))) fun w hw => (ic.arctanh w hw).differentiableAt
  · exact key (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 - w ^ 2)) fun w hw =>
      (ic.hasDerivAt_arcsin hw (root hw) rfl).differentiableAt
  · exact key (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 - w ^ 2)) fun w hw =>
      (ic.hasDerivAt_arccos hw (root hw) rfl).differentiableAt
  · exact key (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => w ^ 2 + 1)) fun w hw =>
      (ic.arcsinh w hw).differentiableAt
  · exact key (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => w - 1)) fun w hw =>
      (ArccoshDerivativeLaws.complex.arccosh w hw (by
        rw [neg_add_eq_sub]; exact Complex.slitPlane_ne_zero hw)).differentiableAt

theorem analyticAt_arctan {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane) : AnalyticAt ℂ ComplexFunctions.arctan z :=
  DifferentiableOn.analyticAt (s := {w : ℂ | 1 + w ^ 2 ∈ Complex.slitPlane})
    (fun w hw => (hasDerivAt_arctan_comp_of_mem_slitPlane (hasDerivAt_id w) hw).differentiableAt.differentiableWithinAt)
    ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 + w ^ 2)).mem_nhds h)

theorem analyticAt_of_hasValueOffCuts (hx : x ∈ V) (env : String → ℂ) (t : ℂ) (e : Expr) : e.isAnalyticIn x = true →
    (∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complex V (Function.update env x v) e) →
      AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) e) t := by
  have const : ∀ a : Expr, x ∉ a.varList → AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t := fun a h => by
    simp only [eval_eq_of_not_mem E h]; exact analyticAt_const
  have varies : ∀ a : Expr, x ∈ a.varList → a.variesWith V = true := fun a h =>
    List.any_eq_true.2 ⟨x, h, by simpa using hx⟩
  have T := TrigAndExpLaws.complexWithHeads E
  induction e with
  | var n =>
    intro _ _
    by_cases h : n = x
    · subst h; simp only [evalWithPowers, Function.update_self]; exact analyticAt_id
    · exact const _ (by simpa [Expr.varList] using fun h' => h h'.symm)
  | int n => intro _ _; exact const _ (by simp [Expr.varList])
  | const c => intro _ _; exact const _ (by simp [Expr.varList])
  | nil | cons => intro _ h; exact absurd h.self_of_nhds (by simp [HasValueOffCuts])
  | head | fn | bind => intro h _; exact const _ (by simpa [Expr.isAnalyticIn] using h)
  | app1 o a ih =>
    intro h hd
    simp only [Expr.isAnalyticIn, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_true] at h
    by_cases hxa : x ∈ a.varList
    swap
    · exact const _ hxa
    · replace h := h.resolve_left (by simp [hxa])
      obtain ⟨ho, h⟩ := h
      have hva := varies a hxa
      have quotient {g k : ℂ → ℂ} (hg : AnalyticAt ℂ g t) (hk : AnalyticAt ℂ k t) (h0 : k t ≠ 0) :
          AnalyticAt ℂ (fun v => g v / k v) t := hg.div hk h0
      have inverse {g : ℂ → ℂ} (o : UnaryOperation) (ho : o = .arctanh ∨ o = .arcsin ∨ o = .arccos ∨ o = .arcsinh ∨ o = .arccosh)
          (h : FieldInterpretation.complex.fnDefined o (g t)) (hg : AnalyticAt ℂ g t) :
          AnalyticAt ℂ (fun v => FieldInterpretation.complex.fn o (g v)) t :=
        AnalyticAt.comp (analyticAt_inverse_function ho h) hg
      cases o <;> simp only [UnaryOperation.isAnalyticWhereDefined, Bool.false_eq_true] at ho <;> simp only [HasValueOffCuts, hva] at hd
      · exact (ih h hd).neg
      · exact Complex.analyticAt_sin.comp (ih h hd)
      · exact Complex.analyticAt_cos.comp (ih h hd)
      all_goals first
        | exact (ih h hd).cexp
        | (have hf := ih h (hd.mono fun _ h => h.1)
           have h0 := hd.self_of_nhds.2
           first
             | exact AnalyticAt.comp (g := ComplexFunctions.arctan) (analyticAt_arctan h0) hf
             | exact inverse .arctanh (by simp) h0 hf
             | exact inverse .arcsin (by simp) h0 hf
             | exact inverse .arccos (by simp) h0 hf
             | exact inverse .arcsinh (by simp) h0 hf
             | exact inverse .arccosh (by simp) h0 hf
             | exact Complex.analyticAt_sinh.comp hf
             | exact Complex.analyticAt_cosh.comp hf
             | exact quotient (Complex.analyticAt_sin.comp hf) (Complex.analyticAt_cos.comp hf) h0
             | exact quotient (Complex.analyticAt_cos.comp hf) (Complex.analyticAt_sin.comp hf) h0
             | exact quotient (Complex.analyticAt_sinh.comp hf) (Complex.analyticAt_cosh.comp hf) h0
             | exact quotient (Complex.analyticAt_cosh.comp hf) (Complex.analyticAt_sinh.comp hf) h0
             | exact quotient analyticAt_const (Complex.analyticAt_cosh.comp hf) h0
             | exact quotient analyticAt_const (Complex.analyticAt_sinh.comp hf) h0
             | exact quotient analyticAt_const (Complex.analyticAt_cos.comp hf) h0
             | exact quotient analyticAt_const (Complex.analyticAt_sin.comp hf) h0)
  | app2 o a b iha ihb =>
    intro h hd
    cases o <;> simp only [Expr.isAnalyticIn, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h <;>
      simp only [HasValueOffCuts] at hd
    · exact (iha h.1 (hd.mono fun _ h => h.1)).add (ihb h.2 (hd.mono fun _ h => h.2))
    · exact (iha h.1 (hd.mono fun _ h => h.1)).sub (ihb h.2 (hd.mono fun _ h => h.2))
    · exact (iha h.1 (hd.mono fun _ h => h.1)).mul (ihb h.2 (hd.mono fun _ h => h.2))
    · exact (iha h.1 (hd.mono fun _ h => h.1)).div (ihb h.2 (hd.mono fun _ h => h.2.1)) hd.self_of_nhds.2.2
    · by_cases ha : x ∈ a.varList
      · have hf := iha h.1 (hd.mono fun _ h => h.1)
        rw [varies a ha] at hd
        change AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a ^ (2⁻¹ : ℂ)) t
        rcases mem_slitPlane_or_eventually_eq_zero hf (hd.mono fun _ h => h.2.2.2) with h0 | h0
        · exact hf.cpow analyticAt_const h0
        · exact (analyticAt_const (v := (0 : ℂ))).congr (h0.mono fun v hv => by simp [hv])
      · exact const _ (by simp [Expr.varList, ha, h.2])
  | pow a p iha ihp =>
    intro h hd
    simp only [Expr.isAnalyticIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [HasValueOffCuts] at hd
    have hf := iha h1 (hd.mono fun _ h => h.1)
    have hq := ihp h2 (hd.mono fun _ h => h.2.1)
    have hd0 := hd.self_of_nhds.2.2
    change AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a ^ evalWithPowers J Q (Function.update env x v) p) t
    by_cases hp : x ∈ p.varList
    · have ha := h3.resolve_right (not_not.2 hp)
      have hne : evalWithPowers J Q env a ≠ 0 := by
        have hc : p.closed = false := by
          rw [← Bool.not_eq_true]
          exact fun hc => absurd hp (by simp [varList_eq_nil_of_closed p hc])
        simp only [hc, Bool.false_eq_true, false_and, false_or, eval_eq_of_not_mem E ha] at hd0
        split at hd0
        · exact (PrincipalValueLaws.complexWithHeads E).pow _ _ hd0
        · exact hd0
      simp only [eval_eq_of_not_mem E ha, Complex.cpow_def_of_ne_zero hne]
      exact (analyticAt_const.mul hq).cexp
    · simp only [eval_eq_of_not_mem E hp] at hd0 ⊢
      by_cases ha : x ∈ a.varList
      · refine analyticAt_cpow_const hf ?_
        rw [varies a ha] at hd0
        rcases hd0 with ⟨-, n, hn, h⟩ | h | ⟨h, k, hk⟩
        · exact .inl ⟨n, (intValue?_eq_some_iff _ _).1 hn, h⟩
        · exact .inr h
        · exact .inl ⟨k, hk, fun _ => h⟩
      · simp only [eval_eq_of_not_mem E ha]; exact analyticAt_const

end Analytic

end OSR.FractionalPower
