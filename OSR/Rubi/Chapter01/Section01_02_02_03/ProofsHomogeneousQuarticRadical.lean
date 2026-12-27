module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRule016AndUnreleasedRule095
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SquareRootCalc

@[expose] public noncomputable section

/-! # Remove a homogeneous quartic root from a reciprocal -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical : CalculusRule :=
  let x2 := Expr.pow (.var "x") (.int 2)
  let q := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") x2)
  let R := Expr.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.int 2)
  { rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical"
    conditions := [.eq (.var "a") (.int 0)]
    result := .app2 .mul (.app2 .div x2 R) (.var "I1")
    integrals := [("I1", .app2 .div (.int 1) (.app2 .mul x2 q))]
    description := "Extract the locally constant quartic-root factor, leaving a rational integrand" }

def rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.heads : List HeadSemantics := []

private theorem quartic_root_factor_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} (S : SquareRootLaws I) {c t : 𝕜}
    (hD : I.rootDefined (c * t ^ 4) 2) (hR : I.root (c * t ^ 4) 2 ≠ 0) :
    t ≠ 0 ∧ HasDerivAt (fun v => v ^ 2 / I.root (c * v ^ 4) 2) 0 t := by
  have hsq := S.sq _ hD
  have hq : c * t ^ 4 ≠ 0 := hsq ▸ pow_ne_zero _ hR
  have ht : t ≠ 0 := fun ht => hq (by simp [ht])
  have h := (S.deriv _ hD hq).comp t ((hasDerivAt_pow 4 t).const_mul c)
  refine ⟨ht, ((hasDerivAt_pow 2 t).fun_div h hR).congr_deriv ?_⟩
  let r := I.root (c * t ^ 4) 2
  change (2 * t ^ 1 * r - t ^ 2 * (2⁻¹ * r⁻¹ * (c * (4 * t ^ 3)))) / r ^ 2 = 0
  change r ^ 2 = _ at hsq
  change r ≠ 0 at hR
  generalize r = z at hsq hR ⊢
  field_simp [hR]
  rw [hsq]
  ring

private theorem homogeneous_quartic_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (S : SquareRootLaws I) :
    let r := rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  intro env hc t hF
  have h4 (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using K.pow_int v 4
  simp [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical,
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients,
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    K.pow_two, K.pow_neg_one, h4, -eventually_and] at hc hF ⊢
  simp only [hc, zero_add] at hF ⊢
  let Q := fun v : 𝕜 => env "d" + env "e" * v ^ 2
  let R := fun v : 𝕜 => I.root (env "c" * v ^ 4) 2
  have hS : ∀ᶠ v in 𝓝 t, I.rootDefined (env "c" * v ^ 4) 2 ∧ Q v ≠ 0 ∧ R v ≠ 0 := by
    filter_upwards [hF] with v hv
    exact ⟨hv.1, mul_ne_zero_iff.mp (K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.2.imp_left (fun h => mul_ne_zero h.1 h.2)))⟩
  refine ⟨hS.mono (fun v hv => ⟨(quartic_root_factor_derivative S hv.1 hv.2.2).1, hv.2.1⟩), fun Φ hΦ => ⟨hS.mono (fun _ hv => ⟨hv.1, hv.2.2⟩), ?_⟩⟩
  obtain ⟨hD, hQ, hRn⟩ := hS.self_of_nhds
  have ⟨ht, h⟩ := quartic_root_factor_derivative S hD hRn
  refine (h.fun_mul hΦ).congr_deriv ?_
  change 0 * Φ "I1" t + (t ^ 2 / R t) * ((Q t)⁻¹ * (t ^ 2)⁻¹) = (R t)⁻¹ * (Q t)⁻¹
  field_simp [ht, hQ, hRn]
  simp

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical_holds_real :
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.HoldsForAllExponentsWithHeads
      rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.heads],
    fun E _ => homogeneous_quartic_reduction (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)⟩

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical_holds_complex :
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.HoldsForAllExponentsWithHeads
      rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical.heads],
    fun E _ => homogeneous_quartic_reduction (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)⟩

def homogeneousQuarticSample (k : String) : ℝ := if k = "a" ∨ k = "d" then 0 else 1

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical_instance :
    let r := rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real homogeneousQuarticSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real homogeneousQuarticSample r.body := by
  norm_num [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionHomogeneousRadical,
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients,
    rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,
    homogeneousQuarticSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

end OSR.Rubi
