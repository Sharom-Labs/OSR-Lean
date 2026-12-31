module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechWithStationaryFactors
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
import OSR.Toolkit.ExponentialRoot
import OSR.Toolkit.InverseSecantSubstitution

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def twiceSechSlope : Expr := .app2 .mul (.int 2) (.var "e")
def sechCoordinate : Expr := .app1 .exp
  (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))
def sechCoordinateOrder : Expr :=
  .app2 .div (.app2 .add (.app2 .mul (.var "e") (.var "n")) sechExponentialRate) twiceSechSlope
def sechCoordinateScale : Expr := .app2 .div (.app2 .mul (.pow (.int 2) (.var "n"))
  (.app1 .exp (.app2 .mul
    (.app2 .sub (.app2 .mul (.var "c") (.var "a"))
      (.app2 .div (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.var "e")))
    (.app1 .ln (.var "F"))))) twiceSechSlope

/-- The rational chart is common to the sech and csch exponential coordinates. -/
def reciprocalHyperbolicRationalChart (sign : ℤ) (template : CalculusRule) : CalculusRule :=
  { template with
    id := template.id ++ "ByRationalSubstitution"
    shape := .antiderivSubst
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0), .int sechCoordinateOrder]
    offCutComplex := []
    result := .app2 .mul sechCoordinateScale (.var "I1")
    substs := [("I1", sechCoordinate)]
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .sub sechCoordinateOrder (.int 1)))
      (.pow (.app2 .add (.int sign) (.var "x")) (.app2 .mul (.int (-1)) (.var "n"))))] }

/-- At integer transformed order, the exponential coordinate gives a rational residual, even at a hypergeometric parameter pole. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution : CalculusRule :=
  reciprocalHyperbolicRationalChart 1 rubi06_07_07Rule021ExpTimesSechPowerClosedForm

def weightedReciprocalHyperbolicBody (op : UnaryOperation) (useExp : Bool) : Expr :=
  let p : Expr := .app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  .app2 .mul (if useExp then .app1 .exp (.app2 .mul p (.app1 .ln (.var "F"))) else .pow (.var "F") p)
    (.pow (.app1 op (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))


private theorem sech_or_csch_exp_chart {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} (L : TrigAndExpLaws I) (isSech : Bool) (u : K)
    (h : I.fnDefined (if isSech then .sech else .csch) u) :
    ((if isSech then (1 : K) else -1) + I.exp (2 * u)) ≠ 0 ∧
    I.fn (if isSech then .sech else .csch) u =
      2 * I.exp u * ((if isSech then (1 : K) else -1) + I.exp (2 * u))⁻¹ := by
  have h2 : I.exp (2 * u) = I.exp u ^ 2 := by rw [two_mul, L.exp_add, sq]
  let y := I.exp u
  have hy : y ≠ 0 := L.exp_ne _
  have hcEq : I.fn (if isSech then .cosh else .sinh) u =
      ((if isSech then (1 : K) else -1) + I.exp (2 * u)) / (2 * y) := by
    cases isSech <;> simp only [Bool.false_eq_true, ↓reduceIte, L.sinh_exp, L.cosh_exp, h2, ← show y = I.exp u from rfl] <;>
      field_simp <;> ring
  have h0 : I.fn (if isSech then .cosh else .sinh) u ≠ 0 := by
    cases isSech
    · exact L.csch_ne _ h
    · exact L.sech_ne _ h
  refine ⟨fun hh => h0 (by rw [hcEq, hh, zero_div]), ?_⟩
  have hInv : I.fn (if isSech then .sech else .csch) u =
      (I.fn (if isSech then .cosh else .sinh) u)⁻¹ := by
    cases isSech
    · exact L.csch_eq _
    · exact L.sech_eq _
  rw [hInv, hcEq, inv_div, div_eq_mul_inv]

private theorem reciprocal_hyperbolic_rational_substitution_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen K) (hexp : ∀ a (j : ℤ), I.exp (j * a) = I.exp a ^ j)
    (hpow : ∀ u p, I.lnDefined u → P.pow u p = I.exp (p * I.ln u))
    (template : CalculusRule) (isSech : Bool) (sign : ℤ) (useExp : Bool := false)
    (hyperbolic : ∀ u, I.fnDefined (if isSech then .sech else .csch) u →
      ((sign : K) + I.exp (2 * u)) ≠ 0 ∧ I.fn (if isSech then .sech else .csch) u = 2 * I.exp u * ((sign : K) + I.exp (2 * u))⁻¹) :
    let r := reciprocalHyperbolicRationalChart sign template
    SubstitutionHoldsForAllExponents I P "x" r.conditions
      (weightedReciprocalHyperbolicBody (if isSech then .sech else .csch) useExp) r.result r.integrals r.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [reciprocalHyperbolicRationalChart, sechCoordinateScale, sechCoordinateOrder,
    sechCoordinate, twiceSechSlope, sechExponentialRate] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨⟨n, hn⟩, he, ⟨hF, h2e⟩, j, hj⟩ := hc
  let U (v : K) := env "d" + env "e" * v
  let y (v : K) := I.exp (2 * U v)
  let A := (env "c" * env "a" - env "b" * env "c" * env "d" / env "e") * I.ln (env "F")
  let C := P.pow 2 (env "n") * I.exp A / (2 * env "e")
  refine ⟨y, fun v => y v * (2 * env "e"), fun _ => C, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro t hD _
  have hDef : I.fnDefined (if isSech then .sech else .csch) (U t) := by
    cases isSech <;> cases useExp <;> simp [weightedReciprocalHyperbolicBody, TermIsDefined, exprValue, U, Function.update, hF] at hD <;> tauto
  have hU : HasDerivAt U (env "e") t := by
    simpa [U] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hy : HasDerivAt y (y t * (2 * env "e")) t := (L.fn.exp _).comp t (hU.const_mul 2)
  have Z0 := L.fn.exp_ne (2 * U t)
  obtain ⟨Q0, hsech⟩ := hyperbolic (U t) hDef
  have hj' : (env "e" * env "n" + env "b" * env "c" * I.ln (env "F")) = (j : K) * (2 * env "e") :=
    (div_eq_iff h2e).mp hj
  have harg : A + (j : K) * (2 * U t) = (env "c" * (env "a" + env "b" * t)) * I.ln (env "F") + (n : K) * U t := by
    linear_combination (norm := (dsimp [A, U]; rw [← hn]; field_simp; ring)) -(U t / env "e") * hj'
  have hj₁ : (j : K) - 1 = ((j - 1 : ℤ) : K) := by push_cast; rfl
  have hn₁ : -1 * env "n" = ((-n : ℤ) : K) := by rw [hn, Int.cast_neg, neg_one_mul]
  have hs : I.exp A * y t ^ j = I.exp ((env "c" * (env "a" + env "b" * t)) * I.ln (env "F")) * I.exp (U t) ^ n := by
    rw [← hexp, ← L.fn.exp_add, harg, L.fn.exp_add, hexp]
  have hR₁ : P.powDefined (y t) ((j : K) - 1) := by
    rw [hj₁]; exact L.pow.int_defined _ _ Z0
  have hR₂ : P.powDefined ((sign : K) + y t) (-1 * env "n") := by
    rw [hn₁]; exact L.pow.int_defined _ _ Q0
  refine ⟨hy, mul_ne_zero Z0 h2e, hasDerivAt_const _ _,
    ⟨⟨⟨hF, h2e⟩, .inr (hj.symm ▸ hR₁)⟩, .inr hR₂⟩, ?_, ?_⟩
  · have hFval : exprValue I P (Function.update env "x" t) (weightedReciprocalHyperbolicBody (if isSech then .sech else .csch) useExp) =
        I.exp (env "c" * (env "a" + env "b" * t) * I.ln (env "F")) * P.pow (I.fn (if isSech then .sech else .csch) (U t)) (env "n") := by
      cases isSech <;> cases useExp <;> simp [weightedReciprocalHyperbolicBody, exprValue, U, Function.update, hpow _ _ hF]
    rw [hFval, hj, hj₁, hn₁, hn, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, hsech,
      mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
    have hzj : y t ^ (j - 1) * y t = y t ^ j := by
      rw [← zpow_add_one₀ Z0, sub_add_cancel]
    calc
      _ = (2 : K) ^ n * ((sign : K) + y t) ^ (-n) * (I.exp A * y t ^ j) := by rw [hs]; ring
      _ = _ := by
        dsimp [C]
        rw [hn, L.pow.pow_int, ← hzj]
        field_simp
  · rw [hn]
    exact ⟨⟨L.pow.int_defined _ n two_ne_zero, he, hF⟩, h2e⟩

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution_holds_real : rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.HoldsForAllExponents .real :=
  reciprocal_hyperbolic_rational_substitution_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real
    ConstantBasePowerLaws.real.exp_int_mul ConstantBasePowerLaws.real.exp_ln
    rubi06_07_07Rule021ExpTimesSechPowerClosedForm true 1 false
    (fun u h => by simpa using sech_or_csch_exp_chart TrigAndExpLaws.real true u h)

private theorem reciprocal_hyperbolic_rational_complex (isSech : Bool) :
    (reciprocalHyperbolicRationalChart (if isSech then 1 else -1)
      (if isSech then rubi06_07_07Rule021ExpTimesSechPowerClosedForm else rubi06_07_07Rule022ExpTimesCschPowerClosedForm)).HoldsForAllExponents .complex := by
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    have hpow : ∀ u p, I.lnDefined u → P.pow u p = I.exp (p * I.ln u) := fun u p h => by
      change u ^ p = Complex.exp (p * Complex.log u)
      rw [Complex.cpow_def_of_ne_zero h, mul_comm]
    let template := if isSech then rubi06_07_07Rule021ExpTimesSechPowerClosedForm else rubi06_07_07Rule022ExpTimesCschPowerClosedForm
    let r := reciprocalHyperbolicRationalChart (if isSech then 1 else -1) template
    let F := weightedReciprocalHyperbolicBody (if isSech then .sech else .csch) true
    have hx : r.x = "x" := by cases isSech <;> rfl
    have hs : r.shape = .antiderivSubst := rfl
    have h : r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) F := by
      unfold CalculusRule.HoldsOnDomain
      rw [hs]
      simp only [hx]
      exact reciprocal_hyperbolic_rational_substitution_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex
          (fun a j => Complex.exp_int_mul a j) hpow template isSech (if isSech then 1 else -1) true
          (fun u h => by cases isSech <;> simpa using sech_or_csch_exp_chart TrigAndExpLaws.complex _ u h)
    have hp := PrincipalValueLaws.complex
    have hh := holdsOnDomain_mono_of_conditions (r := r) (F := F)
      (D' := HasValueOffCuts I P .complex r.varyingVariables)
      (C' := ConditionHoldsWithPrincipalValues I P .complex) (by cases isSech <;> decide)
      (fun _ _ _ hF => definedWithPowers_of_hasValueOffCuts hp (by cases isSech <;> decide) hF)
      (fun _ hc c hm => conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues hp (by
        change c ∈ r.conditions at hm
        simp [r, reciprocalHyperbolicRationalChart] at hm
        rcases hm with rfl | rfl | rfl <;> decide) (hc c hm))
      (fun _ _ _ => hasValueOffCuts_of_definedWithPowers hp _) h
    change r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables)
      (ConditionHoldsWithPrincipalValues I P .complex) r.body
    unfold CalculusRule.HoldsOnDomain at hh ⊢
    rw [hs] at hh ⊢
    rw [hx] at hh ⊢
    intro env hc t hD
    have hF' : I.lnDefined (env "F") := by
      have hq := hc _ (List.mem_of_getElem? (i := 2) rfl)
      simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, sechCoordinateOrder, twiceSechSlope,
        sechExponentialRate, evalWithPowers] at hq
      exact hq.1.1
    have hS : ∀ᶠ v in 𝓝 t, HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" v) F :=
      hD.mono fun v hv => by
        cases isSech <;>
          simp [r, reciprocalHyperbolicRationalChart, template, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, rubi06_07_07Rule022ExpTimesCschPowerClosedForm,
            HasValueOffCuts, F, weightedReciprocalHyperbolicBody, evalWithPowers, Function.update, hF'] at hv ⊢ <;>
          exact hv.2
    obtain ⟨hd, hh'⟩ := hh env hc t hS
    refine ⟨hd, fun Φ hΦ => (hh' Φ hΦ).imp_right fun hderiv => hderiv.congr_deriv ?_⟩
    cases isSech <;>
      simp [r, reciprocalHyperbolicRationalChart, template, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, rubi06_07_07Rule022ExpTimesCschPowerClosedForm,
        F, weightedReciprocalHyperbolicBody, evalWithPowers, Function.update, hpow _ _ hF']

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution_holds_complex : rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.HoldsForAllExponents .complex :=
  reciprocal_hyperbolic_rational_complex true

/-- At integer transformed order the csch coordinate also gives a rational residual, with its pole retained. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution : CalculusRule := reciprocalHyperbolicRationalChart (-1) rubi06_07_07Rule022ExpTimesCschPowerClosedForm

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution_holds_real : rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution.HoldsForAllExponents .real :=
  reciprocal_hyperbolic_rational_substitution_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real
    ConstantBasePowerLaws.real.exp_int_mul ConstantBasePowerLaws.real.exp_ln
    rubi06_07_07Rule022ExpTimesCschPowerClosedForm false (-1) false
    (fun u h => by simpa using sech_or_csch_exp_chart TrigAndExpLaws.real false u h)

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution_holds_complex : rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitution.HoldsForAllExponents .complex :=
  reciprocal_hyperbolic_rational_complex false

/-- A fixed weight can be retained as written, including negative real bases with a defined fixed exponent. -/
def reciprocalHyperbolicRationalChartWithConstantWeight (sign : ℤ) (template : CalculusRule) : CalculusRule :=
  { template with
    id := template.id ++ "ByRationalSubstitutionWithConstantWeight"
    offCutComplex := []
    shape := .antiderivSubst
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0),
      .or (.eq (.var "b") (.int 0)) (.eq (.var "c") (.int 0))]
    result := .app2 .mul
      (.app2 .div (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.var "a"))) (.pow (.int 2) (.var "n"))) (.var "e")) (.var "I1")
    substs := [("I1", .app1 .exp (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .sub (.var "n") (.int 1)))
      (.pow (.app2 .add (.int sign) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.var "n"))))] }

private theorem reciprocal_hyperbolic_rational_constant_weight_real (isSech : Bool) :
    (reciprocalHyperbolicRationalChartWithConstantWeight (if isSech then 1 else -1)
      (if isSech then rubi06_07_07Rule021ExpTimesSechPowerClosedForm else rubi06_07_07Rule022ExpTimesCschPowerClosedForm)).HoldsForAllExponents .real := by
  let template := if isSech then rubi06_07_07Rule021ExpTimesSechPowerClosedForm else rubi06_07_07Rule022ExpTimesCschPowerClosedForm
  let r := reciprocalHyperbolicRationalChartWithConstantWeight (if isSech then 1 else -1) template
  have hx : r.x = "x" := by cases isSech <;> rfl
  have hbody : r.body = weightedReciprocalHyperbolicBody (if isSech then .sech else .csch) false := by
    cases isSech <;> rfl
  change SubstitutionHoldsForAllExponents _ _ r.x r.conditions r.body r.result r.integrals r.substs
  rw [hx, hbody]
  let L := InterpretationLaws.real
  apply L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real
  intro env hc
  simp only [r, reciprocalHyperbolicRationalChartWithConstantWeight] at hc ⊢
  simp only [weightedReciprocalHyperbolicBody, Bool.false_eq_true, ↓reduceIte]
  read_rule at hc ⊢
  obtain ⟨⟨n, hn⟩, he, hb⟩ := hc
  let u (v : ℝ) := env "d" + env "e" * v
  let y (v : ℝ) := Real.exp (u v)
  let W := (env "F") ^ (env "c" * env "a")
  let C := W * (2 : ℝ) ^ env "n" / env "e"
  refine ⟨y, fun v => y v * env "e", fun _ => C, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro t ht _
  have hconst : env "c" * (env "a" + env "b" * t) = env "c" * env "a" := by
    rcases hb with hb | hc <;> simp [*]
  have hSource : PowerExtension.real.powDefined (env "F") (env "c" * (env "a" + env "b" * t)) ∧
      FieldInterpretation.real.fnDefined (if isSech then .sech else .csch) (u t) := by
    cases isSech <;> simp [TermIsDefined, exprValue, Function.update, u] at ht ⊢ <;> tauto
  have hW : PowerExtension.real.powDefined (env "F") (env "c" * env "a") := hconst ▸ hSource.1
  have hu : HasDerivAt u (env "e") t := by
    simpa [u] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hy : HasDerivAt y (y t * env "e") t := (Real.hasDerivAt_exp _).comp t hu
  have y0 : y t ≠ 0 := (Real.exp_pos _).ne'
  let sign : ℝ := if isSech then 1 else -1
  have h2 : Real.exp (2 * u t) = y t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  obtain ⟨q0, hsech⟩ : sign + y t ^ 2 ≠ 0 ∧
      FieldInterpretation.real.fn (if isSech then .sech else .csch) (u t) = 2 * y t * (sign + y t ^ 2)⁻¹ := by
    have hm := sech_or_csch_exp_chart L.fn isSech (u t) hSource.2
    change sign + Real.exp (2 * u t) ≠ 0 ∧
      FieldInterpretation.real.fn (if isSech then .sech else .csch) (u t) =
        2 * y t * (sign + Real.exp (2 * u t))⁻¹ at hm
    rwa [h2] at hm
  have hs : env "n" - 1 = ((n - 1 : ℤ) : ℝ) := by rw [hn, Int.cast_sub, Int.cast_one]
  have hn' : -1 * env "n" = ((-n : ℤ) : ℝ) := by rw [hn, Int.cast_neg, neg_one_mul]
  have hp : PowerExtension.real.powDefined (sign + y t ^ 2) (-1 * env "n") := by
    rw [hn']; exact L.pow.int_defined _ _ q0
  have hcast : (((if isSech then 1 else -1 : ℤ) : ℝ)) = sign := by cases isSech <;> simp [sign]
  rw [hcast]
  refine ⟨hy, mul_ne_zero y0 he, hasDerivAt_const _ _, ⟨.inr ⟨y0, n - 1, hs⟩, ?_⟩, ?_, ?_⟩
  · exact .inr hp
  · have heval : exprValue FieldInterpretation.real PowerExtension.real (Function.update env "x" t)
        (.app1 (if isSech then .sech else .csch)
          (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) =
        FieldInterpretation.real.fn (if isSech then .sech else .csch) (u t) := by
      cases isSech <;> simp [exprValue, Function.update, u]
    rw [heval]
    rw [hconst, hs, hn', hn, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, hsech,
      mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
    have heq : y t ^ (n - 1) * y t = y t ^ n := by rw [← zpow_add_one₀ y0, sub_add_cancel]
    dsimp [C, W]
    rw [hn, Real.rpow_intCast, ← heq]
    field_simp
    rfl
  · rw [hn]
    exact ⟨⟨.inr hW, .inr ⟨two_ne_zero, n, rfl⟩⟩, he⟩

/-- The weighted sech rule with fixed weight has a rational chart without a logarithm. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight : CalculusRule := reciprocalHyperbolicRationalChartWithConstantWeight 1 rubi06_07_07Rule021ExpTimesSechPowerClosedForm

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight_holds_real : rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight.HoldsForAllExponents .real :=
  reciprocal_hyperbolic_rational_constant_weight_real true

/-- The weighted csch rule with fixed weight has a rational chart without a logarithm. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitutionWithConstantWeight : CalculusRule := reciprocalHyperbolicRationalChartWithConstantWeight (-1) rubi06_07_07Rule022ExpTimesCschPowerClosedForm

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitutionWithConstantWeight_holds_real : rubi06_07_07Rule022ExpTimesCschPowerClosedFormByRationalSubstitutionWithConstantWeight.HoldsForAllExponents .real :=
  reciprocal_hyperbolic_rational_constant_weight_real false

end OSR.Rubi
