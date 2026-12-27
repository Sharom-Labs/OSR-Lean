module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.ShiftedRootQuotient
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.TrigonometricRadicands
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionInIntegralSums

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

/-! Substitutions with a factor `√(cos² w) / cos w` -/

/-! ## Rules proved by a record with the same or weaker conditions -/

section

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

/-! ### The quotient `y = G / M` with `G ^ 2 = g v`, `M ^ 2 = 1 + u`, and `u ^ 2 + v ^ 2 = 1` -/

section Quotient

variable {K : Type} [Field K] [CharZero K] {u v g G M f : K}

omit [CharZero K] in
private theorem root_quotient_sq (hG : G ^ 2 = g * v) (hM : M ^ 2 = 1 + u) :
    (G * M⁻¹) ^ 2 = g * v * (1 + u)⁻¹ := by
  rw [mul_pow, inv_pow, hG, hM]

private theorem root_quotient_fourth (M0 : M ≠ 0) (hG : G ^ 2 = g * v) (hM : M ^ 2 = 1 + u)
    (q : u ^ 2 + v ^ 2 = 1) : (G * M⁻¹) ^ 4 = g ^ 2 * (1 - u) * (1 + u)⁻¹ := by
  have W0 : 1 + u ≠ 0 := hM ▸ pow_ne_zero 2 M0
  rw [show (G * M⁻¹) ^ 4 = ((G * M⁻¹) ^ 2) ^ 2 by ring, root_quotient_sq hG hM]
  linear_combination (norm := (field_simp; ring)) g ^ 2 * ((1 + u) ^ 2)⁻¹ * q

private theorem root_quotient_radicand (g0 : g ≠ 0) (M0 : M ≠ 0) (hG : G ^ 2 = g * v) (hM : M ^ 2 = 1 + u)
    (q : u ^ 2 + v ^ 2 = 1) : 1 + -1 * (G * M⁻¹) ^ 4 * (g ^ 2)⁻¹ = 2 * u * (1 + u)⁻¹ := by
  have W0 : 1 + u ≠ 0 := hM ▸ pow_ne_zero 2 M0
  rw [root_quotient_fourth M0 hG hM q]
  field_simp
  ring

private theorem root_quotient_deriv (g0 : g ≠ 0) (v0 : v ≠ 0) (M0 : M ≠ 0) (hM : M ^ 2 = 1 + u)
    (q : u ^ 2 + v ^ 2 = 1) :
    2⁻¹ * (G * (g * v)⁻¹) * (g * (-u * f)) * M⁻¹ +
      G * (-1 * M ^ (-2 : ℤ) * (2⁻¹ * (M * (1 + u)⁻¹) * (v * f))) = -(f * G) * (2 * M * v)⁻¹ := by
  have W0 : 1 + u ≠ 0 := hM ▸ pow_ne_zero 2 M0
  have h : M ^ (-2 : ℤ) = (1 + u)⁻¹ := by rw [← hM, zpow_neg]; norm_cast
  rw [h]
  linear_combination (norm := (field_simp; ring)) -(f * G) * (2 * M * v * (1 + u))⁻¹ * q -
    f * v * G * (2 * (1 + u) ^ 2 * M)⁻¹ * hM

end Quotient

end OSR.Toolkit

namespace OSR.Rubi

private theorem one_add_mem_slitPlane_of_root_defined {z : ℂ}
    (h : FieldInterpretation.complex.rootDefined z 2) : 1 + z ∈ Complex.slitPlane := by
  rcases h.2 with h | rfl
  · rcases h with h | h
    · exact .inl (by simp [Complex.add_re]; linarith)
    · exact .inr (by simpa [Complex.add_im] using h)
  · simp

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.1.2.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 73 (OSR legacy ID)., off the branch cut of 1 + sin(e + f x) -/
theorem rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) (Q : ShiftedRootQuotientLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.conditions rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.body F' [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.conditions F' rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.result rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.integrals rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, -⟩ := hc
  obtain ⟨rG, rS, hS⟩ := hF
  have q := L.fn.sq (e + f * x)
  have S0 := left_ne_zero_of_mul hS
  have B0 := right_ne_zero_of_mul hS
  have W0 := L.pow.ne_zero _ _ hz
  have rM := L.root_of_half _ _ 1 hz (by norm_num)
  have M0 := L.root_ne_zero rM W0
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have c0 := right_ne_zero_of_mul V0
  have RS := L.root_sq _ rS
  have s0 : I.sin (e + f * x) ≠ 0 := RS ▸ pow_ne_zero 2 S0
  have RG := L.root_sq _ rG
  have RM := L.root_sq _ rM
  obtain ⟨r2, T0⟩ := L.root_of_pos _ Q.two
  have T0 := L.root_ne_zero r2 T0
  obtain ⟨rR, hR⟩ := Q.quotient _ rS s0 rM W0
  have eD : (a + b) * g ^ 2 + (a + -1 * b) * (I.root (g * I.cos (e + f * x)) 2 * (I.root (1 + I.sin (e + f * x)) 2)⁻¹) ^ 4 =
      2 * g ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.sin (e + f * x))⁻¹ := by
    rw [root_quotient_fourth M0 RG RM q]
    field_simp
    ring
  rw [root_quotient_radicand g0 M0 RG RM q, eD, root_quotient_deriv g0 c0 M0 RM q, root_quotient_sq RG RM]
  have R0 : I.root (2 * I.sin (e + f * x) * (1 + I.sin (e + f * x))⁻¹) 2 ≠ 0 := left_ne_zero_of_mul (hR ▸ mul_ne_zero T0 S0)
  have D0 : 2 * g ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.sin (e + f * x))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 g0)) B0) (inv_ne_zero W0)
  have n4 : (-4 : 𝕜) ≠ 0 := by norm_num
  refine ⟨⟨⟨rG, rM, M0⟩, V0, W0⟩, ⟨⟨pow_ne_zero 2 g0, rR⟩, mul_ne_zero D0 R0⟩, ⟨⟨⟨n4, r2⟩, g0⟩, f0⟩, ?_, .inl ?_⟩
  · rw [(eq_mul_inv_iff_mul_eq₀ M0).2 hR]
    generalize I.root (g * I.cos (e + f * x)) 2 = G at *
    generalize I.root (1 + I.sin (e + f * x)) 2 = M at *
    generalize I.root (I.sin (e + f * x)) 2 = S at *
    generalize I.root 2 2 = Z at *
    generalize I.sin (e + f * x) = s at *
    generalize I.cos (e + f * x) = c at *
    field_simp
    ring
  · exact mul_ne_zero (L.root_ne_zero rG V0) (inv_ne_zero hS)

/-- Instance over both fields: `a = 2`, `b = g = f = 1`, and `e = π/4`, near `x = 0`. -/
theorem rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_real : rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.HoldsForAllExponents .real := by
  refine rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_of_laws
    InterpretationLaws.real TrigLawsNearPoint.real shiftedRootQuotientLaws_real nonzeroDerivativeMapsAreOpen_real ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution] at h1 ⊢
  have hz0 := (real_root_defined_two _).1 h1.2.1
  exact .inl (by change 0 < 1 + Real.sin _; change 0 ≤ Real.sin _ at hz0; linarith)

theorem rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_complex : rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_of_laws
    InterpretationLaws.complex TrigLawsNearPoint.complex shiftedRootQuotientLaws_complex nonzeroDerivativeMapsAreOpen_complex ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution] at h1 ⊢
  exact .inl (one_add_mem_slitPlane_of_root_defined h1.2.1)

/-- The discriminant root in the coefficient and residual integrands must be defined and nonzero. -/
def rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot : CalculusRule := { rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution with
  id := "integration.rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot"
  conditions := rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution.conditions ++
    [.ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
      (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)] }

theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) (Q : ShiftedRootQuotientLaws I) (_hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.conditions rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.body F' [((.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.conditions F' rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.result rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.integrals rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.substs := by
  refine L.substitution_same_two (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hF' => ?_
  obtain ⟨hN, hv, hz⟩ := hB env hc x hF'
  rw [hv]
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot, rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot] at hc hF hz hN ⊢
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, d0, f0, a0, -, rq, q0⟩ := hc
  obtain ⟨rG, rS, hS⟩ := hF
  have q' := L.fn.sq (e + f * x)
  have q : I.cos (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2 = 1 := by rw [add_comm]; exact q'
  have S0 := left_ne_zero_of_mul hS
  have B0 := right_ne_zero_of_mul hS
  have W0 := L.pow.ne_zero _ _ hz
  have rM := L.root_of_half _ _ 1 hz (by norm_num)
  have M0 := L.root_ne_zero rM W0
  have V0 : d * I.sin (e + f * x) ≠ 0 := by
    have := T.add_mul_sin_linear_ne_zero (a := 0) (b := d) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1)
      (by simpa using d0) (.inl f0)
    rwa [zero_add] at this
  have s0 := right_ne_zero_of_mul V0
  have RS := L.root_sq _ rS
  have c0 : I.cos (e + f * x) ≠ 0 := RS ▸ pow_ne_zero 2 S0
  have RG := L.root_sq _ rG
  have RM := L.root_sq _ rM
  have Rq := L.root_sq _ rq
  obtain ⟨r2, T0⟩ := L.root_of_pos _ Q.two
  have T0 := L.root_ne_zero r2 T0
  obtain ⟨rR, hR⟩ := Q.quotient _ rS c0 rM W0
  have eR := root_quotient_radicand d0 M0 RG RM q
  have eY := root_quotient_sq RG RM
  have ed : 2⁻¹ * (I.root (d * I.sin (e + f * x)) 2 * (d * I.sin (e + f * x))⁻¹) * (d * (I.cos (e + f * x) * f)) *
        (I.root (1 + I.cos (e + f * x)) 2)⁻¹ + I.root (d * I.sin (e + f * x)) 2 *
        (-1 * I.root (1 + I.cos (e + f * x)) 2 ^ (-2 : ℤ) * (2⁻¹ * (I.root (1 + I.cos (e + f * x)) 2 * (1 + I.cos (e + f * x))⁻¹) *
          (-I.sin (e + f * x) * f))) = f * I.root (d * I.sin (e + f * x)) 2 * (2 * I.root (1 + I.cos (e + f * x)) 2 * I.sin (e + f * x))⁻¹ := by
    have := root_quotient_deriv (G := I.root (d * I.sin (e + f * x)) 2) (f := -f) d0 s0 M0 RM q
    rw [show I.cos (e + f * x) * f = -I.cos (e + f * x) * -f by ring, show -I.sin (e + f * x) * f = I.sin (e + f * x) * -f by ring, this]
    ring
  have R0 : I.root (2 * I.cos (e + f * x) * (1 + I.cos (e + f * x))⁻¹) 2 ≠ 0 := left_ne_zero_of_mul (hR ▸ mul_ne_zero T0 S0)
  have K0 : 2 * I.cos (e + f * x) * (1 + I.cos (e + f * x))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero W0)
  have eP : (d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹)) *
      (d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹)) =
      2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹ := by
    linear_combination (norm := (field_simp; ring)) -(d ^ 2) * Rq + a ^ 2 * d ^ 2 * ((1 + I.cos (e + f * x)) ^ 2)⁻¹ * q
  have P0 : 2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero a0) (pow_ne_zero 2 d0)) B0) (inv_ne_zero W0)
  have D1 := left_ne_zero_of_mul (eP ▸ P0)
  have D2 := right_ne_zero_of_mul (eP ▸ P0)
  have fq := mul_ne_zero f0 q0
  rw [eR, eY, ed, (eq_mul_inv_iff_mul_eq₀ M0).2 hR]
  have R1 := mul_ne_zero (mul_ne_zero T0 S0) (inv_ne_zero M0)
  refine ⟨2 * I.root 2 2 * d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) * (f * I.root (-1 * a ^ 2 + b ^ 2) 2)⁻¹,
    -1 * 2 * I.root 2 2 * d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) * (f * I.root (-1 * a ^ 2 + b ^ 2) 2)⁻¹,
    ⟨⟨rG, rM, M0⟩, V0, W0⟩, ⟨⟨⟨rq, pow_ne_zero 2 d0, rR⟩, mul_ne_zero D1 R1⟩, K0⟩,
    ⟨⟨⟨rq, pow_ne_zero 2 d0, rR⟩, mul_ne_zero D2 R1⟩, K0⟩, ?_, fun _ _ => ⟨⟨⟨⟨r2, rq⟩, rq, fq⟩, ⟨r2, rq⟩, rq, fq⟩, rfl⟩⟩
  have hk : (b + I.root (-1 * a ^ 2 + b ^ 2) 2) * (d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹))⁻¹ -
      (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) * (d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹))⁻¹ =
      2 * a * I.root (-1 * a ^ 2 + b ^ 2) 2 * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) *
        (2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹)⁻¹ := by
    rw [← eP]
    generalize d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹ = Y at *
    generalize I.root (-1 * a ^ 2 + b ^ 2) 2 = r at *
    have h1 : (d * (b + r) + a * Y) * (d * (b + r) + a * Y)⁻¹ = 1 := mul_inv_cancel₀ D1
    have h2 : (d * (b + -1 * r) + a * Y) * (d * (b + -1 * r) + a * Y)⁻¹ = 1 := mul_inv_cancel₀ D2
    rw [mul_inv]
    linear_combination (-(b + r) * (d * (b + r) + a * Y)⁻¹) * h2 + (b + -1 * r) * (d * (b + -1 * r) + a * Y)⁻¹ * h1
  have h3 : I.root (d * I.sin (e + f * x)) 2 * (I.root (I.cos (e + f * x)) 2 * (a + b * I.sin (e + f * x)))⁻¹ =
      2 * I.root 2 2 * d * (f * I.root (-1 * a ^ 2 + b ^ 2) 2)⁻¹ * (2 * a * I.root (-1 * a ^ 2 + b ^ 2) 2 * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) *
        (2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹)⁻¹) *
        ((I.root 2 2 * I.root (I.cos (e + f * x)) 2 * (I.root (1 + I.cos (e + f * x)) 2)⁻¹)⁻¹ *
        (f * I.root (d * I.sin (e + f * x)) 2 * (2 * I.root (1 + I.cos (e + f * x)) 2 * I.sin (e + f * x))⁻¹)) := by
    generalize I.root (-1 * a ^ 2 + b ^ 2) 2 = r at *
    field_simp
  rw [h3, ← hk]
  generalize I.root 2 2 * I.root (I.cos (e + f * x)) 2 * (I.root (1 + I.cos (e + f * x)) 2)⁻¹ = R at *
  generalize d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) = E1 at *
  generalize d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) = E2 at *
  ring

/-- Instance over both fields: `a = d = f = 1`, `b = 2`, and `e = π/4`, near `x = 0`. -/
theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_real : rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.HoldsForAllExponents .real := by
  refine rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_of_laws
    InterpretationLaws.real TrigLawsNearPoint.real shiftedRootQuotientLaws_real nonzeroDerivativeMapsAreOpen_real ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot] at h1 ⊢
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution] at h1 ⊢
  have hz0 := (real_root_defined_two _).1 h1.2.1
  exact .inl (by change 0 < 1 + Real.cos _; change 0 ≤ Real.cos _ at hz0; linarith)

theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_off_all_cuts : rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.HoldsOffAllCuts .complex := by
  refine rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_of_laws
    InterpretationLaws.complex TrigLawsNearPoint.complex shiftedRootQuotientLaws_complex nonzeroDerivativeMapsAreOpen_complex ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot] at h1 ⊢
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution] at h1 ⊢
  exact .inl (one_add_mem_slitPlane_of_root_defined h1.2.1)

end OSR.Rubi

end
