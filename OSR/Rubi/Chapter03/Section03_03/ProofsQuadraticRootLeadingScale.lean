module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedLocallyConstantFactor
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantSlope

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- On the printed nonpositive-intercept chart, normalize by the quadratic coefficient. -/
def rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale : CalculusRule :=
  { rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting with
    id := "integration.rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale"
    legacyId := none
    conditions := [.ge (.int 0) (.var "f")]
    result := .app2 .mul (.pow (.app2 .root (.var "g") (.int 2)) (.int (-1))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
        (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "f") (.pow (.var "g") (.int (-1))))
        (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1))))]
    offCutComplex := [] }

def rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale.heads : List HeadSemantics := []

/-- At every regular real source point with `f≤0`, the source itself forces `g>0`. -/
theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale_holds_real : rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale.HoldsForAllExponentsWithHeads rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  have hf := hc _ (List.mem_cons_self ..)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hf
  let L := InterpretationLaws.realWithHeads E
  have hf0 : env "f" ≤ 0 := hf.elim le_of_lt (fun h => le_of_eq h.symm)
  have dom v (h : DefinedWithPowers _ (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting.body) : 0 < env "f" + env "g" * v ^ 2 := by
    slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at h
    rw [L.pow.pow_two] at h
    have hr := h.2.1.2
    have hn := h.2.2.elim (fun ⟨k, hk, h⟩ => by
      have he := Option.some.inj ((by simp : _ = some (-1)).symm.trans hk)
      subst k
      exact h (by norm_num)) (L.pow.ne_zero _ _)
    exact lt_of_le_of_ne hr.2 (Ne.symm (L.ne_zero_of_root_ne_zero hr hn))
  have hg : 0 < env "g" := by
    have ht := dom t hF.self_of_nhds
    by_contra! hn
    exact (not_lt_of_ge (add_nonpos hf0 (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg t)))) ht
  have hd (v : ℝ) : env "f" + env "g" * v ^ 2 = env "g" * (env "f" * (env "g")⁻¹ + v ^ 2) := by
    field_simp
  have pos v (hv : 0 < env "f" + env "g" * v ^ 2) : 0 < env "f" * (env "g")⁻¹ + v ^ 2 := by
    rw [hd] at hv
    exact pos_of_mul_pos_right hv hg.le
  refine ⟨fun _ => (Real.sqrt (env "g"))⁻¹, hasDerivAt_const t _, ?_, ?_⟩
  · slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale]
    slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting]
    rw [L.pow.pow_two, L.pow.pow_neg_one, L.pow.pow_neg_one, L.pow.pow_neg_one]
    simp only [show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).root u 2 = Real.sqrt u from fun _ => rfl]
    rw [hd, Real.sqrt_mul hg.le, mul_inv]
    ring
  · filter_upwards [hF] with v hv
    have hv' := pos v (dom v hv)
    slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingWithLeadingScale] at hv ⊢
    slope_values [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting] at hv
    simp only [rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting, Function.update_self, L.pow.pow_two, L.pow.pow_neg_one]
    refine ⟨⟨hv.1, ⟨⟨.inl ⟨-1, by simp, fun _ => hg.ne'⟩,
      .inl ⟨2, by simp, by norm_num⟩⟩, ⟨intValue_two, hv'.le⟩⟩,
       .inl ⟨-1, by simp, fun _ => (Real.sqrt_pos.2 hv').ne'⟩⟩, ?_⟩
    exact ⟨⟨⟨intValue_two, hg.le⟩, .inl ⟨-1, by simp,
      fun _ => (Real.sqrt_pos.2 hg).ne'⟩⟩, rfl⟩

end OSR.Rubi
