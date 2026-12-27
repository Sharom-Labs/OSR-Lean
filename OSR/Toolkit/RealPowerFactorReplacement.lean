module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues

/-! # Replace a real power by a positive factor on its source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Locally the replacement carries the entire variable magnitude of the original factor. -/
def RealPowerFactorReplacement (F H : Expr) : Prop :=
  ∀ (env : String → ℝ) (t : ℝ),
    let ρ := fun v => Function.update env "x" v
    DefinedWithPowers .real .real (ρ t) F →
      ∃ K : ℝ, ∀ᶠ v in 𝓝 t, DefinedWithPowers .real .real (ρ v) F →
        DefinedWithPowers .real .real (ρ v) H ∧
        0 < evalWithPowers .real .real (ρ v) H ∧
        evalWithPowers .real .real (ρ v) F = K * evalWithPowers .real .real (ρ v) H

/-- For a continuous base `B`, a local positive scale between `|B|` and `G` becomes a local
constant quotient between `B^p` and `G^p`. The source determines which signs are allowed. -/
theorem real_power_factor_replacement (B G : Expr) (p : String) (px : p ≠ "x")
    (h : ∀ (env : String → ℝ) (t : ℝ),
      let ρ := fun v => Function.update env "x" v
      let W := fun v => evalWithPowers .real .real (ρ v) B
      DefinedWithPowers .real .real (ρ t) B → PowerExtension.real.powDefined (W t) (env p) →
      ContinuousAt W t ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ v in 𝓝 t, DefinedWithPowers .real .real (ρ v) B →
        DefinedWithPowers .real .real (ρ v) G ∧ |W v| = c * evalWithPowers .real .real (ρ v) G) :
    RealPowerFactorReplacement (.pow B (.var p)) (.pow G (.var p)) := by
  intro env t
  simp only [DefinedWithPowers, evalWithPowers, Function.update_of_ne px, Expr.closed,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, true_and, Toolkit.real_pow_eq]
  rintro ⟨hB,hp⟩
  obtain ⟨hc,c,hc0,hcG⟩ := h env t hB hp
  obtain ⟨K,hK⟩ := eventually_rpow_eq_const_mul_abs_rpow hc ((real_pow_defined_iff _ _).1 hp)
  refine ⟨K * c ^ env p, ?_⟩
  filter_upwards [hK,hcG] with v ⟨hn,hv⟩ hg hsrc
  obtain ⟨hG, he⟩ := hg hsrc.1
  have hpos : 0 < evalWithPowers .real .real (Function.update env "x" v) G :=
    pos_of_mul_pos_right (he ▸ abs_pos.mpr hn) hc0.le
  refine ⟨⟨hG,(real_pow_defined_iff _ _).2 (.inl hpos)⟩,Real.rpow_pos_of_pos hpos _,?_⟩
  rw [hv, he, Real.mul_rpow hc0.le hpos.le, mul_assoc]

/-- Carry a weight on the left or right of the replaced power, or replace the whole integrand. -/
def withPowerWeight (weight : Option (Bool × Expr)) (F : Expr) : Expr :=
  weight.elim F fun (left,W) => if left then .app2 .mul W F else .app2 .mul F W

/-- Make the replacement with a locally constant quotient in front of the remaining integral. -/
def realPowerFactorRule (r : CalculusRule) (F H : Expr) (weight : Option (Bool × Expr)) : CalculusRule :=
  { r with
    id := r.id ++ "AbsoluteBase"
    conditions := []
    excluded := []
    offCutReal := []
    offCutComplex := []
    result := .app2 .mul (.app2 .div F H) (.var "I1")
    integrals := [("I1", withPowerWeight weight H)] }

theorem realPowerFactorRule_holds (r : CalculusRule) (F H : Expr) (weight : Option (Bool × Expr))
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") (hb : r.body = withPowerWeight weight F)
    (hClean : containsNoIntegral ["I1"] (.app2 .div F H) = true)
    (h : RealPowerFactorReplacement F H) : (realPowerFactorRule r F H weight).HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents,realPowerFactorRule, hs,hx,hb]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide,hClean⟩ ?_
  intro env _ t ht
  simp only [← (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2] at ht
  have hFt : DefinedWithPowers .real .real (Function.update env "x" t) F := by
    rcases weight with _ | ⟨left,W⟩
    · exact ht
    · cases left
      · exact ht.1
      · exact ht.2
  obtain ⟨K,hK⟩ := h env t hFt
  refine ⟨K, ?_⟩
  filter_upwards [hK] with v hv hsrc
  have he := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  simp only [AllIntegrandsDefined, ← (he _ _).1, ← (he _ _).2] at hsrc ⊢
  rcases weight with _ | ⟨left,W⟩
  · obtain ⟨hd,hpos,hval⟩ := hv hsrc
    exact ⟨⟨hd,trivial⟩,⟨hsrc,hd,hpos.ne'⟩,(div_eq_iff hpos.ne').2 hval,hval.symm⟩
  · cases left <;> simp only [withPowerWeight, Option.elim,Bool.false_eq_true,ite_false,ite_true,DefinedWithPowers,evalWithPowers] at hsrc ⊢
    · obtain ⟨hd,hpos,hval⟩ := hv hsrc.1
      exact ⟨⟨⟨hd,hsrc.2⟩,trivial⟩,⟨hsrc.1,hd,hpos.ne'⟩,(div_eq_iff hpos.ne').2 hval,by rw [hval,mul_assoc]⟩
    · obtain ⟨hd,hpos,hval⟩ := hv hsrc.2
      exact ⟨⟨⟨hsrc.1,hd⟩,trivial⟩,⟨hsrc.2,hd,hpos.ne'⟩,(div_eq_iff hpos.ne').2 hval,by rw [hval]; ring⟩

end OSR.Toolkit
