module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.TrigUnknown

@[expose] public section

/-!
# Rubi section 4.3.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.conditions rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.body F'
      [((.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.conditions F' rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.result rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, q1, q2⟩ := hc
  obtain ⟨⟨⟨d0, h1⟩, d2, h2⟩, d1, h3⟩ := hF
  have n0 := L.pow.ne_zero _ _ hz
  have t0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have a0 := L.pow.ne_zero _ _ h2
  have D := FunctionHasDerivativeAt.cot L.fn d1 rfl
  have DT := FunctionHasDerivativeAt.tan L.fn d0 rfl
  have e0 := L.fn.tan_eq_cot_inv (e + f * x)
  have e1 : a + b * (I.tan (e + f * x)) = (I.tan (e + f * x)) * (b + a * (I.fn .cot (e + f * x))) :=
      by
    rw [e0]
    field_simp
    ring
  have b0 : b + a * (I.fn .cot (e + f * x)) ≠ 0 := fun h => a0 (by rw [e1, h, mul_zero])
  have b1 := L.pow.int_defined _ j b0
  have h4 := L.pow.defined_of_eq_add_int j hz (add_comm (j : 𝕜) p)
  have h5 := L.pow.pow_eq_pow_mul_zpow j n0 (add_comm (j : 𝕜) p)
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ hz
  have s1 := zpow_ne_zero j n0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [e0]
    field_simp
    ring
  · have e2 : (I.tan (e + f * x)) ^ j = ((I.fn .cot (e + f * x)) ^ j)⁻¹ := by rw [e0, inv_zpow]
    rw [h5, L.pow.pow_int, L.pow.pow_int, e1, mul_zpow, e2]
    field_simp

theorem rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.conditions rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.body rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting] at hc'
  simp only [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting] at hv
      grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.heads rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.heads]) rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting]))

end OSR.Rubi
