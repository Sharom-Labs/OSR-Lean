module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.0.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.conditions rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.body F'
      [((.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e"))
        (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.conditions F' rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.result
      rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e0 : I.sin (2 * e + 2 * f * x) = 2 * (I.sin (e + f * x)) * (I.cos (e + f * x)) := by
    rw [← L.fn.sin_two]
    congr 1
    ring
  have e1 : I.cos (2 * e + 2 * f * x) = 1 - 2 * (I.sin (e + f * x)) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have w0 := L.pow.ne_zero _ _ hz
  have s0 : (I.sin (e + f * x)) ≠ 0 := fun h => w0 (by rw [e0, h]; ring)
  have c0 : (I.cos (e + f * x)) ≠ 0 := fun h => w0 (by rw [e0, h]; ring)
  have dw := L.root_of_half _ _ 1 hz (by norm_num)
  have w1 := L.root_ne_zero dw w0
  have s := L.fn.sq (e + f * x)
  have t1 := left_ne_zero_of_mul h3
  have t2 := right_ne_zero_of_mul h3
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [e0, e1]
    field_simp
    linear_combination -f * s
  · generalize I.root (I.sin (2 * e + 2 * f * x)) 2 = W at *
    field_simp

theorem rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.conditions rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.body rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting] at hc'
  simp only [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (2 * (env "e"))) (b := (2 * (env "f")))
        (by simp_all)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.heads rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.heads]) rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting]))

end OSR.Rubi
