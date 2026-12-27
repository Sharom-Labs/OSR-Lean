module

public import OSR.Toolkit.RealPowerFactorReplacement
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues

/-! # Move a reciprocal factor between two real powers. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The shared magnitude after moving a reciprocal factor from the second power into the first. -/
theorem eventually_distributed_power_factors {U V W : ℝ → ℝ} {t p n g : ℝ}
    (hU : ContinuousAt U t) (hV : ContinuousAt V t)
    (DU : PowerExtension.real.powDefined (U t) p) (DV : PowerExtension.real.powDefined (V t) n)
    (hg : g ≠ 0) (hW : ∀ᶠ v in 𝓝 t, U v * V v = g * W v) :
    ∃ K : ℝ, ∀ᶠ v in 𝓝 t, U v ≠ 0 ∧ W v ≠ 0 ∧
      U v ^ p * V v ^ n = K * (|U v| ^ (p - n) * |W v| ^ n) := by
  obtain ⟨K,hK⟩ := eventually_rpow_eq_const_mul_abs_rpow hU ((real_pow_defined_iff _ _).1 DU)
  obtain ⟨L,hL⟩ := eventually_rpow_eq_const_mul_abs_rpow hV ((real_pow_defined_iff _ _).1 DV)
  refine ⟨K * L * |g| ^ n, ?_⟩
  filter_upwards [hK,hL,hW] with v ⟨hu,hup⟩ ⟨hv,hvp⟩ hw
  have huP := abs_pos.2 hu
  have hgP := abs_pos.2 hg
  have hw0 : W v ≠ 0 := fun hh => (mul_ne_zero hu hv) (by rw [hw,hh,mul_zero])
  have hAbs := congrArg abs hw
  simp only [abs_mul] at hAbs
  have hV : |V v| = |g| * |W v| / |U v| := (eq_div_iff huP.ne').2 (by rw [mul_comm, hAbs])
  refine ⟨hu,hw0,?_⟩
  rw [hup,hvp,hV,Real.div_rpow (mul_nonneg hgP.le (abs_nonneg _)) huP.le,
    Real.mul_rpow hgP.le (abs_nonneg _),Real.rpow_sub huP]
  ring

/-- Place the unchanged factor between the two powers in both source and residual. -/
def separatedPowerProduct (U W V : Expr) : Expr := .app2 .mul (.app2 .mul U W) V

/-- Redistribute a pair of powers, carrying the middle factor unchanged. -/
def distributedPowerRule (r : CalculusRule) (U V M N W : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "AbsoluteBases"
    conditions := []
    excluded := []
    offCutReal := []
    offCutComplex := []
    result := .app2 .mul (.app2 .div (.app2 .mul U V) (.app2 .mul M N)) (.var "I1")
    integrals := [("I1",separatedPowerProduct M W N)] }

theorem distributedPowerRule_holds (r : CalculusRule) (U V M N W : Expr)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") (hb : r.body = separatedPowerProduct U W V)
    (hClean : containsNoIntegral ["I1"] (.app2 .div (.app2 .mul U V) (.app2 .mul M N)) = true)
    (h : RealPowerFactorReplacement (.app2 .mul U V) (.app2 .mul M N)) :
    (distributedPowerRule r U V M N W).HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents,distributedPowerRule, hs,hx,hb]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide,hClean⟩ ?_
  intro env _ t ht
  have he := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  simp only [← (he _ _).2, separatedPowerProduct, DefinedWithPowers] at ht
  obtain ⟨K,hK⟩ := h env t ⟨ht.1.1,ht.2⟩
  refine ⟨K, ?_⟩
  filter_upwards [hK] with v hv hsrc
  simp only [AllIntegrandsDefined, ← (he _ _).1, ← (he _ _).2,separatedPowerProduct,DefinedWithPowers,evalWithPowers,and_true] at hsrc ⊢
  obtain ⟨hd,hpos,hval⟩ := hv ⟨hsrc.1.1,hsrc.2⟩
  refine ⟨⟨⟨hd.1,hsrc.1.2⟩,hd.2⟩,⟨⟨hsrc.1.1,hsrc.2⟩,hd,hpos.ne'⟩,(div_eq_iff hpos.ne').2 hval,?_⟩
  simp only [evalWithPowers] at hval
  calc
    _ = K * (evalWithPowers .real .real (Function.update env "x" v) M *
        evalWithPowers .real .real (Function.update env "x" v) N) *
        evalWithPowers .real .real (Function.update env "x" v) W := by ring
    _ = _ := by rw [← hval]; ring

end OSR.Toolkit
