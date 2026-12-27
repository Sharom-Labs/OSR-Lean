module

public import OSR.Toolkit.RealTrigProductPowers
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

/-! # Pull a scale out of a power over the entire real source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The source power before taking out the scale. -/
def scaledPower (scale exponent : String) : Expr :=
  .pow (.app2 .mul (.var scale) (.var "x")) (.var exponent)

/-- The unscaled power on an absolute base. -/
def unscaledAbsolutePower (exponent : String) : Expr := .pow (.app1 .abs (.var "x")) (.var exponent)

/-- Move the scale to a locally constant factor, carrying the other factor unchanged. -/
def scaledPowerReduction (r : CalculusRule) (scale exponent : String) (weight : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "AbsoluteBase"
    conditions := []
    result := .app2 .mul (.app2 .div (scaledPower scale exponent) (unscaledAbsolutePower exponent)) (.var "I1")
    integrals := [("I1", .app2 .mul (unscaledAbsolutePower exponent) weight)] }

/-- The quotient is locally constant, with no restrictions on the scale or exponent beyond
source definedness. In particular no integer-part head is needed. -/
theorem scaledPowerReduction_holds (r : CalculusRule) (d m : String) (weight : Expr)
    (hd : d ≠ "x") (hm : m ≠ "x") (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hF : r.body = .app2 .mul (scaledPower d m) weight)
    (clean : containsNoIntegral ["I1"] (.app2 .div (scaledPower d m) (unscaledAbsolutePower m)) = true) :
    (scaledPowerReduction r d m weight).HoldsForAllExponents .real := by
  simp only [scaledPowerReduction, CalculusRule.HoldsForAllExponents, hs,hx,hF]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide, clean⟩ ?_
  intro env _ t ht
  have he := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  have hadd : P.powDefined (env d * t) (env m) := by
    simpa only [TermIsDefined, scaledPower, exprValue, Function.update_self, Function.update_of_ne hd,
      Function.update_of_ne hm, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] using ht.1
  have hc : ContinuousAt (fun v : ℝ => env d * v) t := continuousAt_id.const_mul _
  obtain ⟨Q,hQ⟩ := eventually_rpow_eq_const_mul_abs_rpow hc ((real_pow_defined_iff _ _).1 hadd)
  refine ⟨Q * |env d| ^ env m, ?_⟩
  filter_upwards [hQ] with v ⟨hv,hq⟩ hsrc
  have hv0 := right_ne_zero_of_mul hv
  have hp := Real.rpow_pos_of_pos (abs_pos.2 hv0) (env m)
  have hpow : P.powDefined |v| (env m) := (real_pow_defined_iff _ _).2 (.inl (abs_pos.2 hv0))
  have eq : (env d * v) ^ env m = (Q * |env d| ^ env m) * |v| ^ env m := by
    rw [hq, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
  have hdiv : (env d * v) ^ env m / |v| ^ env m = Q * |env d| ^ env m := by
    rw [eq, mul_div_cancel_right₀ _ hp.ne']
  simp only [AllIntegrandsDefined, scaledPower, unscaledAbsolutePower, ← (he _ _).1, ← (he _ _).2,
    DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne hd, Function.update_of_ne hm,
    Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, real_abs_defined,
    real_interpretation_abs_eq, Toolkit.real_pow_eq] at hsrc ⊢
  refine ⟨⟨hpow,hsrc.2⟩, ⟨hsrc.1,hpow,hp.ne'⟩, hdiv, ?_⟩
  rw [eq]
  ring

/-- The unchanged affine trigonometric power in the binomial-phase rules. -/
def binomialTrigPower (k : TrigMonomial) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 k.op
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")

/-- Witness with `e = -1`, `m = 1/2`, `a = 3`, `c = 1 + π/4`, and the other parameters `1`. -/
def scaledPowerExampleEnv : String → ℝ := fun s =>
  if s = "e" then -1 else if s = "m" then 1/2 else if s = "a" then 3 else
    if s = "c" then 1 + Real.pi/4 else 1

/-- Source defined near `x = -1`, where the signed unscaled power has no value. -/
def ScaledPowerExample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real scaledPowerExampleEnv c) ∧
    ∀ᶠ v : ℝ in 𝓝 (-1), DefinedWithPowers .real .real (Function.update scaledPowerExampleEnv "x" v) r.body

/-- The instance is shared by all four binomial-phase rules. -/
theorem scaledPowerExample (r : CalculusRule) (k : TrigMonomial) (hs : r.conditions = [])
    (hF : r.body = .app2 .mul (scaledPower "e" "m") (binomialTrigPower k))
    (hk : 0 < 3 + k.value (Real.pi / 4)) : ScaledPowerExample r := by
  let z (v : ℝ) := 1 + Real.pi/4 + v
  have hz0 : z (-1) = Real.pi/4 := by dsimp [z]; ring
  have hz : ContinuousAt z (-1) := continuousAt_id.const_add _
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hs0 : Real.sin (z (-1)) ≠ 0 := by rw [hz0,Real.sin_pi_div_four]; exact hR.ne'
  have hc0 : Real.cos (z (-1)) ≠ 0 := by rw [hz0,Real.cos_pi_div_four]; exact hR.ne'
  have hq : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 3 + k.value (z v) := by
    refine (((k.continuousAt hs0 hc0).comp hz).const_add 3).eventually_const_lt ?_
    simpa only [Function.comp_apply, hz0] using hk
  refine ⟨by simp [hs], ?_⟩
  have hx : ∀ᶠ v : ℝ in 𝓝 (-1), v < 0 := continuousAt_id.eventually_lt_const (by norm_num)
  filter_upwards [hx,hq,(Real.continuous_sin.continuousAt.comp hz).eventually_ne hs0,
    (Real.continuous_cos.continuousAt.comp hz).eventually_ne hc0] with v hv hq hS hC
  have hn : PowerExtension.real.powDefined v 1 := (real_pow_defined_iff _ _).2 (.inr ⟨hv.ne,1,by norm_num⟩)
  have hp : PowerExtension.real.powDefined (3+k.value (z v)) 1 := (real_pow_defined_iff _ _).2 (.inl hq)
  have hm : PowerExtension.real.powDefined (-v) (1/2) := (real_pow_defined_iff _ _).2 (.inl (neg_pos.mpr hv))
  cases k <;> simp only [hF, scaledPower, binomialTrigPower, DefinedWithPowers, evalWithPowers, Expr.closed,
      Bool.false_eq_true, false_and, false_or, true_and, and_true, Toolkit.real_pow_eq, Real.rpow_one,
      TrigMonomial.op, scaledPowerExampleEnv, String.reduceEq, Function.update_self,
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
      Function.update_of_ne (by decide : "n" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
      ite_true, ite_false, one_mul, neg_one_mul, hm, hn]
  all_goals first | exact hp | exact ⟨hS, hp⟩ | exact ⟨hC,hp⟩

end OSR.Toolkit
