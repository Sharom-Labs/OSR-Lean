module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules035To036OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit

@[expose] public section
noncomputable section

/-! # Splitting a quadratic at an integral order, including repeated factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Factor without excluding a double root; keep the written scales and integral branch. -/
def rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales : CalculusRule := { rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:20"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.conditions
      rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.body rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.result
      rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hp, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD.self_of_nhds) (hfac t)
    (m := m)

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_real : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_complex : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_off_all_cuts

/-- Factor without excluding a double root; keep the written scales and integral branch. -/
def rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales : CalculusRule := { rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:36"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.conditions
      rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.body rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.result
      rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hp, hf, hg⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (f + g * x) * (a * f⁻¹ + c * g⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * f⁻¹ + c * g⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hL : ∀ᶠ x in 𝓝 t, f + g * x ≠ 0 := hQ.mono fun x hx =>
    left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx)
  have hLp : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) := hL.mono fun x hx => by
    exact_mod_cast K.int_defined _ (n + 1) hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_one _ hL.self_of_nhds, K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_real : rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_complex : rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
