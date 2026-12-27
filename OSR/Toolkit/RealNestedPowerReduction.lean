module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.NestedAbsolutePowers
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

/-! # Real nested powers under an integral

A defined `(b w^p)^m` is locally a constant times `|w|^(m p)`. The ratio to
this positive power carries the sign and scale; the other factors of the
integrand need not have any fixed sign. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Locally flatten a scaled nested power without imposing a sign on `w`. -/
theorem eventually_nested_power_eq_abs {w : ℝ → ℝ} {b p m t : ℝ}
    (hw : ContinuousAt w t) (hp : PowerExtension.real.powDefined (w t) p)
    (hm : PowerExtension.real.powDefined (b * w t ^ p) m) :
    ∃ K : ℝ, ∀ᶠ v in 𝓝 t, 0 < |w v| ^ (m*p) ∧ (b * w v ^ p) ^ m = K * |w v| ^ (m*p) := by
  have nz := ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hp)
  obtain ⟨K, hK⟩ := (((IsPositiveMultipleNear.abs hw nz).rpow ((real_pow_defined_iff _ _).1 hp)).const_mul b).rpow
    ((real_pow_defined_iff _ _).1 hm)
  refine ⟨K, ?_⟩
  filter_upwards [hK, hw.eventually_ne nz] with v hv hn
  rwa [← Real.rpow_mul (abs_nonneg _), mul_comm p m] at hv

/-- The AST of the scaled nested power `(b w^p)^m`. -/
def nestedRealPower (w b p m : Expr) : Expr := .pow (.app2 .mul b (.pow w p)) m

/-- The positive power used in the residual integrand. -/
def flattenedRealPower (w p m : Expr) : Expr := .pow (.app1 .abs w) (.app2 .mul m p)

/-- A weight may have factors before and after the final multiplication in the source. -/
def nestedPowerWeight (l : Option Expr) (q W : Expr) (leading : Bool := false) : Expr :=
  .app2 .mul (l.elim W (fun L => if leading then .app2 .mul L W else .app2 .mul W L)) q

/-- Rewrite a nested power, leaving all other factors as given. The source expression
and its domain are not changed. No parameter conditions are required. -/
def nestedRealPowerReduction (r : CalculusRule) (w : Expr) (b p m : String) (q : Expr) (l : Option Expr) (leading : Bool := false) : CalculusRule :=
  let H := flattenedRealPower w (.var p) (.var m)
  let F := nestedRealPower w (.var b) (.var p) (.var m)
  { r with
    id := r.id ++ "AbsoluteBase"
    conditions := []
    result := .app2 .mul (.app2 .div F H) (.var "I1")
    integrals := [("I1",nestedPowerWeight l q H leading)] }

/-- The rule follows from continuity of the trigonometric base at its defined points. -/
theorem nestedRealPowerReduction_holds_ordered (leading : Bool) (r : CalculusRule) (w : Expr) (b p m : String)
    (q : Expr) (l : Option Expr) (bx : b ≠ "x") (px : p ≠ "x") (mx : m ≠ "x")
    (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hF : r.body = nestedPowerWeight l q (nestedRealPower w (.var b) (.var p) (.var m)) leading)
    (hC : ∀ env t, TermIsDefined FieldInterpretation.real PowerExtension.real (Function.update env "x" t) w →
      ContinuousAt (fun v => exprValue FieldInterpretation.real PowerExtension.real (Function.update env "x" v) w) t)
    (hClean : containsNoIntegral ["I1"] (.app2 .div (nestedRealPower w (.var b) (.var p) (.var m))
      (flattenedRealPower w (.var p) (.var m))) = true) :
    (nestedRealPowerReduction r w b p m q l leading).HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents, nestedRealPowerReduction, hs, hx, hF]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide, hClean⟩ ?_
  intro env _ t ht
  have he := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  let W := fun v => evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) w
  have hh : TermIsDefined FieldInterpretation.real PowerExtension.real (Function.update env "x" t)
      (nestedRealPower w (.var b) (.var p) (.var m)) := by
    cases l <;> cases leading <;> simp only [nestedPowerWeight, TermIsDefined, Option.elim,
      Bool.false_eq_true, if_false, if_true] at ht
    all_goals first | exact ht.1 | exact ht.1.1 | exact ht.1.2
  have HH := hh
  simp only [nestedRealPower, TermIsDefined, exprValue, Function.update_of_ne bx,
    Function.update_of_ne px, Function.update_of_ne mx, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, Toolkit.real_pow_eq] at HH
  simp only [← (he _ _).1] at HH
  have h := eventually_nested_power_eq_abs (w := W) (b := env b) (p := env p) (m := env m)
    (by simpa only [W,(he _ _).1] using hC env t HH.1.1) HH.1.2 HH.2
  obtain ⟨K,hK⟩ := h
  refine ⟨K, ?_⟩
  filter_upwards [hK] with v hv hsrc
  cases l <;> cases leading <;> simp only [nestedPowerWeight, Option.elim, Bool.false_eq_true, if_false, if_true, flattenedRealPower, nestedRealPower,
    AllIntegrandsDefined, TermIsDefined, exprValue, Function.update_of_ne bx, Function.update_of_ne px,
    Function.update_of_ne mx, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_pow_eq,
    Expr.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_and, and_true,
    ← (he _ _).1, ← (he _ _).2, DefinedWithPowers, evalWithPowers] at hsrc ⊢
  case' none.false => rcases hsrc with ⟨⟨⟨hw,hs⟩,hm⟩,hq⟩
  case' none.true => rcases hsrc with ⟨⟨⟨hw,hs⟩,hm⟩,hq⟩
  case' some.false => rcases hsrc with ⟨⟨⟨⟨hw,hs⟩,hm⟩,hl⟩,hq⟩
  case' some.true => rcases hsrc with ⟨⟨hl,⟨⟨hw,hs⟩,hm⟩⟩,hq⟩
  all_goals
    obtain ⟨hp,hval⟩ := hv
    have Hdef : PowerExtension.real.powDefined |W v| (env m * env p) := (real_pow_defined_iff _ _).2
      (.inl (abs_pos.2 (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hs))))
    have hr : (env b * W v ^ env p) ^ env m / |W v| ^ (env m * env p) = K := by
      rw [hval, mul_div_cancel_right₀ _ hp.ne']
    dsimp only [W] at Hdef hr hval hp
    have hn := hp.ne'
    refine ⟨?_, ?_, hr, by rw [hval]; ring⟩
    all_goals repeat' apply And.intro
    all_goals assumption

/-- The reduction with the extra factor to the right of the nested power. -/
theorem nestedRealPowerReduction_holds (r : CalculusRule) (w : Expr) (b p m : String)
    (q : Expr) (l : Option Expr) (bx : b ≠ "x") (px : p ≠ "x") (mx : m ≠ "x")
    (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hF : r.body = nestedPowerWeight l q (nestedRealPower w (.var b) (.var p) (.var m)))
    (hC : ∀ env t, TermIsDefined FieldInterpretation.real PowerExtension.real (Function.update env "x" t) w →
      ContinuousAt (fun v => exprValue FieldInterpretation.real PowerExtension.real (Function.update env "x" v) w) t)
    (hClean : containsNoIntegral ["I1"] (.app2 .div (nestedRealPower w (.var b) (.var p) (.var m))
      (flattenedRealPower w (.var p) (.var m))) = true) :
    (nestedRealPowerReduction r w b p m q l).HoldsForAllExponents .real :=
  nestedRealPowerReduction_holds_ordered false r w b p m q l bx px mx hs hx hF hC hClean

/-- A trigonometric base with the affine phase in these rules. -/
def nestedTrigBase (op : UnaryOperation) : Expr :=
  .app1 op (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))

/-- A quadratic weight, with or without its linear term. -/
def nestedTrigWeight (w : Expr) (linear : Bool) : Expr :=
  let A := if linear then Expr.app2 .add (.var "A") (.app2 .mul (.var "B") w) else .var "A"
  .app2 .add A (.app2 .mul (.var "C") (.pow w (.int 2)))

/-- The additional affine power is carried unchanged. -/
def nestedTrigLinearWeight (w : Expr) : Expr :=
  .pow (.app2 .add (.var "c") (.app2 .mul (.var "d") w)) (.var "n")

/-- Witness parameters for the negative-base instance. -/
def nestedTrigExampleEnv (phase : ℝ) (s : String) : ℝ :=
  if s = "e" then phase else if s = "p" then 2 else
  if s = "m" then -5/3 else if s = "c" then 3 else 1

/-- An instance with `p = 2`, `m = -5/3` and base `-1` at zero. -/
def NestedTrigExample (r : CalculusRule) (phase : ℝ) : Prop :=
  let env := nestedTrigExampleEnv phase
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) r.body

/-- The squared negative base gives a positive source base on a neighbourhood. -/
theorem nestedTrigExample (r : CalculusRule) (w : Expr) (linear extra : Bool) (phase : ℝ)
    (hs : r.conditions = [])
    (hF : r.body = nestedPowerWeight (if extra then some (nestedTrigLinearWeight w) else none)
      (nestedTrigWeight w linear) (nestedRealPower w (.var "b") (.var "p") (.var "m")))
    (hDom : let env v := Function.update (nestedTrigExampleEnv phase) "x" v
      let W v := evalWithPowers FieldInterpretation.real PowerExtension.real (env v) w
      ContinuousAt W 0 ∧ W 0 = -1 ∧ ∀ᶠ v : ℝ in 𝓝 0,
        DefinedWithPowers FieldInterpretation.real PowerExtension.real (env v) w) : NestedTrigExample r phase := by
  let W v := evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update (nestedTrigExampleEnv phase) "x" v) w
  obtain ⟨hC, hw0, hd⟩ := hDom
  have hs0 : W 0 ≠ 0 := by rw [show W 0 = -1 from hw0]; norm_num
  have hn : ∀ᶠ v in 𝓝 0, W v ≠ 0 := hC.eventually_ne hs0
  have hp : ∀ᶠ v in 𝓝 0, 0 < 3+W v := (hC.const_add 3).eventually_const_lt (by
    change (0:ℝ) < 3+W 0
    rw [show W 0 = -1 from hw0]; norm_num)
  refine ⟨by simp [hs], ?_⟩
  filter_upwards [hn,hp,hd] with v hn hp hd
  have hpow : 0 < W v ^ (2:ℝ) := by rw [Real.rpow_two]; exact sq_pos_of_ne_zero hn
  have hdw : PowerExtension.real.powDefined (W v) 2 := (real_pow_defined_iff _ _).2 (.inr ⟨hn,2,by norm_num⟩)
  have hdm : PowerExtension.real.powDefined (W v ^ (2:ℝ)) (-5/3) := (real_pow_defined_iff _ _).2 (.inl hpow)
  have hdp : PowerExtension.real.powDefined (3+W v) 1 := (real_pow_defined_iff _ _).2 (.inl hp)
  have h2 : FieldInterpretation.real.toInt? 2 = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  dsimp only [W] at hdw hdm hdp

  cases extra <;> cases linear <;>
    simp [hF,nestedPowerWeight,nestedTrigWeight,nestedTrigLinearWeight,nestedRealPower,
      DefinedWithPowers,evalWithPowers,nestedTrigExampleEnv,
      hd,hdw,hdm,hdp,h2,Toolkit.real_pow_eq] <;> simpa only [Real.rpow_two] using hdm

/-- A negative scaled secant or cosecant with squared inner power. -/
def nestedReciprocalTrigEnv (weighted : Bool) (phase : ℝ) (s : String) : ℝ :=
  if s = "e" then phase else if s = "p" then 2 else
  if weighted then (if s = "n" then -5/3 else if s = "a" then 3 else 1)
  else (if s = "m" then -5/3 else 1)

/-- The source is defined around the negative reciprocal trigonometric value. -/
def NestedReciprocalTrigExample (r : CalculusRule) (weighted : Bool) (phase : ℝ) : Prop :=
  let env := nestedReciprocalTrigEnv weighted phase
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) r.body

/-- A common instance for the two orders of factors and the two reciprocal functions. -/
theorem nestedReciprocalTrigExample (r : CalculusRule) (w : Expr) (weighted linear : Bool) (phase : ℝ)
    (hs : r.conditions = [])
    (hF : r.body = nestedPowerWeight
      (if weighted then some (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") w)) (.var "m")) else none)
      (nestedTrigWeight w linear)
      (nestedRealPower (.app2 .mul (.var (if weighted then "d" else "b")) w)
        (.var (if weighted then "c" else "a")) (.var "p") (.var (if weighted then "n" else "m"))) weighted)
    (hDom : let env v := Function.update (nestedReciprocalTrigEnv weighted phase) "x" v
      let W v := evalWithPowers FieldInterpretation.real PowerExtension.real (env v) w
      ContinuousAt W 0 ∧ W 0 = -1 ∧ ∀ᶠ v : ℝ in 𝓝 0,
        DefinedWithPowers FieldInterpretation.real PowerExtension.real (env v) w) :
    NestedReciprocalTrigExample r weighted phase := by
  let W v := evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update (nestedReciprocalTrigEnv weighted phase) "x" v) w
  obtain ⟨hC, hw0, hd⟩ := hDom
  have hs0 : W 0 ≠ 0 := by rw [show W 0 = -1 from hw0]; norm_num
  have hn : ∀ᶠ v in 𝓝 0, W v ≠ 0 := hC.eventually_ne hs0
  have hp : ∀ᶠ v in 𝓝 0, 0 < 3+W v := (hC.const_add 3).eventually_const_lt (by
    change (0:ℝ) < 3+W 0
    rw [show W 0 = -1 from hw0]; norm_num)
  refine ⟨by simp [hs], ?_⟩
  filter_upwards [hn,hp,hd] with v hn hp hd
  have hdw : PowerExtension.real.powDefined (W v) 2 := (real_pow_defined_iff _ _).2 (.inr ⟨hn, 2, by norm_num⟩)
  have hdm : PowerExtension.real.powDefined (W v ^ (2:ℕ)) (-5/3) :=
    (real_pow_defined_iff _ _).2 (.inl (sq_pos_of_ne_zero hn))
  have hdp : PowerExtension.real.powDefined (3+W v) 1 := (real_pow_defined_iff _ _).2 (.inl hp)
  have h2 : FieldInterpretation.real.toInt? 2 = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  dsimp only [W] at hdw hdm hdp
  cases weighted <;> cases linear <;>
    simp [hF, nestedPowerWeight, nestedTrigWeight, nestedRealPower, DefinedWithPowers, evalWithPowers,
      nestedReciprocalTrigEnv, hd, hdw, hdm, hdp, h2, Toolkit.real_pow_eq]

end OSR.Toolkit
