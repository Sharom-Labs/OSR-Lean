module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtRepeatedQuadraticRoots
public import OSR.Toolkit.RepeatedQuadraticAffineWeights
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsReleaseRules061To068WithPowersOfLinearAndQuadratic -- shake: keep (export discovers the ordinary proofs here)
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # An affine numerator over a repeated quadratic to the three halves -/

namespace OSR.Rubi.RepeatedThreeHalves

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.CenteredPowerPrimitive (v z add mul quad c x)
open OSR.Toolkit.RepeatedQuadraticAffineWeights (repeated genuine affine)
open OSR.Toolkit.RepeatedQuadraticOrderShift (slope)

abbrev inv (a : Expr) := Expr.pow a (z (-1))
abbrev threeHalves := mul (z 3) (inv (z 2))
abbrev reciprocalPower := inv (.pow quad threeHalves)
abbrev offset := add (mul (mul (z 2) c) (v "d")) (mul (mul (z (-1)) (v "b")) (v "e"))
abbrev primitiveNumerator := add (mul (mul (z (-1)) (v "e")) (mul (inv c) quad))
  (mul (mul (z (-1)) offset) (mul (inv (mul (z 8) (.pow c (z 2)))) slope))
abbrev replacement := mul primitiveNumerator reciprocalPower

/-- The repeated-root identity cancels the quadratic denominator in the derivative,
    without making any choice of square root of its leading coefficient. -/
private theorem centered_inverse_power_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c d e t : 𝕜} (hc : c ≠ 0) (hr : b^2 - 4*a*c = 0)
    (hP : P.powDefined (a+b*t+c*t^2) (3*2⁻¹)) (hP0 : P.pow (a+b*t+c*t^2) (3*2⁻¹) ≠ 0) :
    HasDerivAt (fun u =>
      ((-1)*e*(c⁻¹*(a+b*u+c*u^2)) + (-1)*(2*c*d+(-1)*b*e)*((8*c^2)⁻¹*(b+2*c*u))) *
        (P.pow (a+b*u+c*u^2) (3*2⁻¹))⁻¹)
      ((d+e*t)*(P.pow (a+b*t+c*t^2) (3*2⁻¹))⁻¹) t := by
  let S := fun u : 𝕜 => b + 2*c*u
  let Q := fun u : 𝕜 => a + b*u + c*u^2
  let H := (2*c*d+(-1)*b*e)
  have hQ := hasDerivAt_trinomial a b c t
  have hS : HasDerivAt S (2*c) t := by
    simpa [S] using ((hasDerivAt_id t).const_mul (2*c)).const_add b
  have hV := ((hQ.const_mul c⁻¹).const_mul ((-1)*e)).add
    ((hS.const_mul (8*c^2)⁻¹).const_mul ((-1)*H))
  have hF := K.hasDerivAt_comp_div (f := Q) hP hQ
  refine (hV.fun_mul (hF.inv hP0)).congr_deriv ?_
  have hQ0 := K.ne_zero _ _ hP
  have hSq : S t ^ 2 = 4*c*Q t := by
    dsimp [S, Q]
    linear_combination hr
  let k := P.pow (Q t) (3*2⁻¹)
  have hk : k ≠ 0 := hP0
  have hq : Q t ≠ 0 := hQ0
  change ((-1)*e*(c⁻¹*S t) + (-1)*H*((8*c^2)⁻¹*(2*c)))*k⁻¹ +
    ((-1)*e*(c⁻¹*Q t) + (-1)*H*((8*c^2)⁻¹*S t)) * (-(3*2⁻¹*k*S t/Q t)/k^2) = (d+e*t)*k⁻¹
  generalize hs : S t = s at hSq ⊢
  generalize Q t = q at hq hSq ⊢
  generalize k = r at hk ⊢
  have hSval : s = b+2*c*t := hs.symm
  dsimp [H]
  field_simp
  linear_combination (6*c*d-3*b*e) * hSq + (8*c*q*e) * hSval

theorem holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" [repeated, genuine] (mul affine reciprocalPower) replacement := by
  intro env hc t ht
  have hc := L.allConditionsHold_of_conditions hc
  simp [repeated, genuine, OSR.Toolkit.AffineQuadraticResonance.discriminant, AllConditionsHold,
    ConditionHolds, TermIsDefined, Expr.closed, exprValue] at hc
  obtain ⟨hr, hc⟩ := hc
  have hd : env "b"^2 - 4*env "a"*env "c" = 0 := by simpa only [sub_eq_add_neg] using hr
  have hdom w : DefinedWithPowers I P (Function.update env "x" w) (mul affine reciprocalPower) →
      P.powDefined (env "a" + env "b"*w + env "c"*w^2) (3*2⁻¹) ∧
      P.pow (env "a" + env "b"*w + env "c"*w^2) (3*2⁻¹) ≠ 0 := by
    intro h
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    have hi := h.2.1.2.2
    have h0 := h.2.2
    simp [TermIsDefined, exprValue, Expr.closed, Function.update] at hi h0
    exact ⟨hi.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num)), h0⟩
  refine ⟨ht.mono (fun w h => ?_), ?_⟩
  · apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    exact ⟨by simp [TermIsDefined, exprValue, Expr.closed, Function.update, hc],
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h).2⟩
  · obtain ⟨hP, hP0⟩ := hdom t ht.self_of_nhds
    simp_rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [replacement, primitiveNumerator, offset, reciprocalPower, threeHalves, inv,
      exprValue, Function.update] using centered_inverse_power_derivative L.pow hc hd hP hP0

end OSR.Rubi.RepeatedThreeHalves

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open RepeatedThreeHalves
open OSR.Toolkit.CenteredPowerPrimitive (v z)
open OSR.Toolkit.RepeatedQuadraticAffineWeights (repeated genuine)

/-- Keep the denominator's power as written, and change only its numerator. -/
def rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator : CalculusRule :=
  { rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted with
    id := rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted.id ++ "ByCenteringNumerator"
    result := replacement
    conditions := [repeated, genuine] }

theorem rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator_holds_real :
    rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator.HoldsForAllExponents .real :=
  holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator_holds_complex :
    rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_of_laws InterpretationLaws.complex

local macro "read_case" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, Function.update] $loc)

theorem rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted [] [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm] .real := by
  let env : String → ℝ := fun s => if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> read_case [env] at ⊢
  · have hp : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t hQ
    have hQ0 := hQ.ne'
    have hk : (1 + 2*t + t^2) ^ (3/2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
    read_case [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env, intValue?_eq_some_iff, hQ, hQ0, hk] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, genuine])
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
    · intro env t hs hdelta
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, List.mem_cons, List.not_mem_nil, or_false] at h
      subst cond
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      read_case [hD] at ⊢

theorem rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted [] [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond h
    simp only [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> read_case [env] at ⊢
  · have hp : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
    filter_upwards [hp.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t hq
    have hQ : 1 + 2*t + t^2 ∈ Complex.slitPlane := hq
    have hQ0 := Complex.slitPlane_ne_zero hQ
    read_case [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env, intValue?_eq_some_iff, hQ, hQ0] at ⊢
  · intro E _ rho t hs
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ rho t hs
    · intro env t hs hdelta
      have hC := hs.1 genuine (by simp [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, genuine])
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrintedByCenteringNumerator, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · read_case [repeated, OSR.Toolkit.AffineQuadraticResonance.discriminant, hdelta] at ⊢
      · exact hC
    · intro env t hs hdelta
      refine ⟨?_, hs.2⟩
      intro cond h
      simp only [rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, List.mem_cons, List.not_mem_nil, or_false] at h
      subst cond
      have hD : -(env "b"^2) + 4*env "a"*env "c" ≠ 0 := by
        intro hz
        apply hdelta
        linear_combination -hz
      read_case [hD] at ⊢

end OSR.Rubi
