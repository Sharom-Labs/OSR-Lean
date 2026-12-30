module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocallyConstantSlope

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- On the nonpositive-intercept chart, take the positive leading coefficient out of the power. -/
def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale : CalculusRule :=
  { rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale"
    conditions := [.ge (.int 0) (.var "d"), .nint (.var "q")]
    result := .app2 .mul (.pow (.var "e") (.var "q")) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.pow (.var "x") (.var "m"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1))))
          (.pow (.var "x") (.int 2))) (.var "q")))
      (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
    offCutComplex := [] }

def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale.heads : List HeadSemantics := []

/-- The regular source at nonintegral order forces a positive leading coefficient, including when `d=0`. -/
theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale_holds_real : rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  have hd := hc _ (List.mem_cons_self ..)
  have hq := hc (.nint (.var "q")) (by simp [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hd hq
  have hq0 : ¬ ∃ k : ℤ, env "q" = ↑k := by
    rintro ⟨k, hk⟩
    exact hq k (((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk)
  have hd0 : env "d" ≤ 0 := hd.elim le_of_lt (fun h => le_of_eq h.symm)
  let L := InterpretationLaws.realWithHeads E
  have dom v (h : DefinedWithPowers _ (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.body) : 0 < env "d" + env "e" * v ^ 2 := by
    slope_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting] at h
    rw [L.pow.pow_two] at h
    have hPow := h.1.2.2
    exact hPow.resolve_right (fun h => hq0 h.2)
  have he : 0 < env "e" := by
    have ht := dom t hF.self_of_nhds
    by_contra! hn
    exact (not_lt_of_ge (add_nonpos hd0 (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg t)))) ht
  have heq (v : ℝ) : env "d" + env "e" * v ^ 2 = env "e" * (env "d" * (env "e")⁻¹ + v ^ 2) := by
    field_simp
  have pos v (hv : 0 < env "d" + env "e" * v ^ 2) : 0 < env "d" * (env "e")⁻¹ + v ^ 2 := by
    rw [heq] at hv
    exact pos_of_mul_pos_right hv he.le
  refine ⟨fun _ => (env "e") ^ (env "q"), hasDerivAt_const t _, ?_, ?_⟩
  · slope_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale]
    slope_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]
    rw [L.pow.pow_two, L.pow.pow_neg_one]
    change (_ * ((env "d" + env "e" * t ^ 2) ^ (env "q"))) * _ = (env "e") ^ (env "q") * _
    rw [heq, Real.mul_rpow he.le (pos t (dom t hF.self_of_nhds)).le]
    simp only [show ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p from fun _ _ => rfl]
    ring
  · filter_upwards [hF] with v hv
    have hv' := pos v (dom v hv)
    slope_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithLeadingScale] at hv ⊢
    slope_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting] at hv
    simp only [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, Function.update_self, L.pow.pow_two, L.pow.pow_neg_one]
    exact ⟨⟨⟨hv.1.1, ⟨⟨.inl ⟨-1, by simp, fun _ => he.ne'⟩, .inl ⟨2, by simp, by norm_num⟩⟩, .inl hv'⟩⟩, hv.2⟩, ⟨.inl he, rfl⟩⟩

end OSR.Rubi
