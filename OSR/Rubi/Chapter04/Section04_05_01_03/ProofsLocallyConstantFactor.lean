module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.5.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.conditions rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "m")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.conditions F' rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.result rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" =
      p at *
  obtain ⟨⟨k0, j, hj⟩, q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have eb : b + a * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (a + b * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * (j : 𝕜)) s0 a0 eb
    (u' := (I.cos (e + f * x)) * f) (v' := b * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := a * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have k : m + -1 * (j : 𝕜) = m + (-j : ℤ) := by push_cast; ring
  have g1 := L.pow.defined_of_eq_add_int (-j) z1 k
  have g2 := L.pow.defined_of_eq_add_int (-j) z2 k
  have g3 := L.pow.defined_of_eq_add_int (-j) h2 k
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have s1 := zpow_ne_zero j s0
  have a1 := zpow_ne_zero j a0
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [L.pow.pow_eq_pow_mul_zpow (-j) s0 k, L.pow.pow_eq_pow_mul_zpow (-j) b0 k, L.pow.pow_eq_pow_mul_zpow (-j) a0 k]
  have e2 : (b + a * (I.sin (e + f * x))) ^ (-j) = (I.sin (e + f * x)) ^ (-j) *
      (a + b * (I.fn .csc (e + f * x))) ^ (-j) := by rw [eb, mul_zpow]
  rw [e2]
  simp only [zpow_neg]
  field_simp

theorem rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.conditions rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting] at hc'
  simp only [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.heads rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.heads]) rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting]))

end OSR.Rubi
