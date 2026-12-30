module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsQuotientSubstitutionAtCoincidentRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # firstAffine rational residual for the coincident-affine branch -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace CoincidentQuotientReduction

def firstAffine : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))
def secondAffine : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
def thirdAffine : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
def localFactor : Expr := .app2 .mul (.app2 .mul (.pow firstAffine (.var "m")) (.pow secondAffine (.var "n"))) firstAffine
def rationalResidual : Expr := .app2 .mul (.pow firstAffine (.int (-1))) (.pow thirdAffine (.int (-1)))

def coincidentAffines : Condition :=
  .eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

/-- The equal-root reduction and the nonzero-divisor substitution cover the written selectors. -/
theorem covers_written_selectors {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (m n a b c d : 𝕜)
    (h : m + n + 1 = 0) (hn : ∃ q : ℚ, n = q) :
    b * c = a * d ∨ ((∃ q : ℚ, m = q) ∧ b * c + -1 * a * d ≠ 0) := by
  by_cases hd : b * c = a * d
  · exact .inl hd
  · obtain ⟨q, rfl⟩ := hn
    refine .inr ⟨⟨-q-1, ?_⟩, fun hz => hd ?_⟩
    · push_cast
      linear_combination h
    · linear_combination hz

private theorem rationalResidual_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (cs : List Condition) (h : ∀ env, AllConditionsHold I P env (coincidentAffines :: cs) →
      env "m" + env "n" + 1 = 0 ∧ env "b" * env "c" = env "a" * env "d") :
    ReductionHoldsForAllExponents I P "x" (coincidentAffines :: cs)
      (.app2 .mul (.app2 .mul (.pow firstAffine (.var "m")) (.pow secondAffine (.var "n"))) (.pow thirdAffine (.int (-1))))
      (.app2 .mul localFactor (.var "I1")) [("I1", rationalResidual)] := by
  refine L.reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  obtain ⟨hn, hdet⟩ := h env hc
  simp only [firstAffine, secondAffine, thirdAffine, localFactor, rationalResidual] at hF ⊢
  read_rule at hF ⊢
  let u (v : 𝕜) := env "a" + env "b" * v
  let v₀ (v : 𝕜) := env "c" + env "d" * v
  let κ (v : 𝕜) := P.pow (u v) (env "m") * P.pow (v₀ v) (env "n") * u v
  have hcst : ∀ᶠ v in 𝓝 t, κ v = κ t := by
    refine eventually_const_of_hasDerivAt_zero ?_
    filter_upwards [hF] with v hv
    have hu : u v ≠ 0 := L.pow.ne_zero _ _ hv.1.1
    have hv₀ : v₀ v ≠ 0 := L.pow.ne_zero _ _ hv.1.2
    have hdu : HasDerivAt u (env "b") v := by
      simpa [u] using ((hasDerivAt_id v).const_mul (env "b")).const_add (env "a")
    have hdv : HasDerivAt v₀ (env "d") v := by
      simpa [v₀] using ((hasDerivAt_id v).const_mul (env "d")).const_add (env "c")
    have hU := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt hu hdu
    have hV := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt hv₀ hdv
    have hu' := hU.pow L.pow hv.1.1 (L.alg.ne_zero _ _ hv.1.1)
    have hv' := hV.pow L.pow hv.1.2 (L.alg.ne_zero _ _ hv.1.2)
    refine ((hu'.mul hv').mul hU).deriv.congr_deriv ?_
    have hcross : env "b" * v₀ v = env "d" * u v := by
      dsimp only [u, v₀]
      linear_combination hdet
    have hx : env "b" * (u v)⁻¹ = env "d" * (v₀ v)⁻¹ := by
      field_simp
      simpa only [mul_comm (u v) (env "d")] using hcross
    rw [← hx]
    have he : env "m" * (env "b" * (u v)⁻¹) + env "n" * (env "b" * (u v)⁻¹) + env "b" * (u v)⁻¹ = 0 := by
      linear_combination (env "b" * (u v)⁻¹) * hn
    rw [he, zero_mul]
  refine ⟨κ t, ?_⟩
  filter_upwards [hcst] with v hv hF
  have hu : u v ≠ 0 := L.pow.ne_zero _ _ hF.1.1
  refine ⟨⟨hu, hF.2⟩, hF.1, hv, ?_⟩
  rw [← hv]
  change κ v * ((u v)⁻¹ * (env "e" + env "f" * v)⁻¹) = _
  unfold κ
  field_simp [hu]
  simp only [u, v₀, mul_comm (env "b") v, mul_comm (env "d") v]

end CoincidentQuotientReduction

open CoincidentQuotientReduction


/-- For proportional affine forms, take their locally constant factor outside a rational integral. -/
def rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual : CalculusRule :=
  { rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted with
    id := rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted.id ++ "WithRationalResidual"
    shape := .antiderivRec
    result := .app2 .mul localFactor (.var "I1")
    integrals := [("I1", rationalResidual)]
    substs := []
    conditions := coincidentAffines :: rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted.conditions }

def rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads], fun W _ => ?_⟩
  refine rationalResidual_holds (.realWithHeads W) _ fun env hc => ?_
  simp only [rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, coincidentAffines] at hc
  read_rule at hc
  exact ⟨hc.2.1, hc.1⟩

theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads], fun W _ => ?_⟩
  refine rationalResidual_holds (.complexWithHeads W) _ fun env hc => ?_
  simp only [rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, coincidentAffines] at hc
  read_rule at hc
  exact ⟨hc.2.1, hc.1⟩

/-- For proportional affine forms, take their locally constant factor outside a rational integral. -/
def rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual : CalculusRule :=
  { rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted with
    id := rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted.id ++ "WithRationalResidual"
    shape := .antiderivRec
    result := .app2 .mul localFactor (.var "I1")
    integrals := [("I1", rationalResidual)]
    substs := []
    conditions := coincidentAffines :: rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted.conditions }

def rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads : List HeadSemantics := []

theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads], fun W _ => ?_⟩
  refine rationalResidual_holds (.realWithHeads W) _ fun env hc => ?_
  simp only [rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, coincidentAffines] at hc
  read_rule at hc
  exact ⟨hc.2.1, hc.1⟩

theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrintedWithRationalResidual.heads], fun W _ => ?_⟩
  refine rationalResidual_holds (.complexWithHeads W) _ fun env hc => ?_
  simp only [rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, coincidentAffines] at hc
  read_rule at hc
  exact ⟨hc.2.1, hc.1⟩

end OSR.Rubi
