module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechWithStationaryFactors
import OSR.Toolkit.ExponentialRoot
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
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

/-- At integer transformed order, the exponential coordinate gives a rational residual, even at a hypergeometric parameter pole. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution : CalculusRule :=
  { rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted with
    id := "integration.rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution"
    shape := .antiderivSubst
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0), .int sechCoordinateOrder]
    result := .app2 .mul sechCoordinateScale (.var "I1")
    substs := [("I1", sechCoordinate)]
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .sub sechCoordinateOrder (.int 1)))
      (.pow (.app2 .add (.int 1) (.var "x")) (.app2 .mul (.int (-1)) (.var "n"))))] }

def sechExponentialBody : Expr := .app2 .mul (.app1 .exp (.app2 .mul
  (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.var "F"))))
  (.pow (.app1 .sech (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))

private theorem sech_rational_substitution_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen K) (hexp : ∀ a (j : ℤ), I.exp (j * a) = I.exp a ^ j)
    (hpow : ∀ u p, I.lnDefined u → P.pow u p = I.exp (p * I.ln u)) (useExp : Bool := false) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.conditions
      (if useExp then sechExponentialBody else rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.body)
      rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.result rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.integrals rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution,
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm,
    sechCoordinateScale, sechCoordinateOrder, sechCoordinate, twiceSechSlope, sechExponentialRate] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨⟨n, hn⟩, he, ⟨hF, h2e⟩, j, hj⟩ := hc
  let U (v : K) := env "d" + env "e" * v
  let y (v : K) := I.exp (2 * U v)
  let A := (env "c" * env "a" - env "b" * env "c" * env "d" / env "e") * I.ln (env "F")
  let C := P.pow 2 (env "n") * I.exp A / (2 * env "e")
  refine ⟨y, fun v => y v * (2 * env "e"), fun _ => C, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro t hD _
  have hDef : I.fnDefined .sech (U t) := by
    cases useExp <;> simp [sechExponentialBody, TermIsDefined, exprValue, U, Function.update,
      rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution,
      rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted,
      rubi06_07_07Rule021ExpTimesSechPowerClosedForm, hF] at hD <;> tauto
  have hU : HasDerivAt U (env "e") t := by
    simpa [U] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hy : HasDerivAt y (y t * (2 * env "e")) t := (L.fn.exp _).comp t (hU.const_mul 2)
  have Z0 := L.fn.exp_ne (2 * U t)
  have Y0 := L.fn.exp_ne (U t)
  have E2 : y t = I.exp (U t) ^ 2 := by
    dsimp [y]; rw [two_mul, L.fn.exp_add, sq]
  have hcosh := L.fn.sech_ne (U t) hDef
  have hcEq : I.fn .cosh (U t) = (1 + y t) / (2 * I.exp (U t)) := by
    rw [L.fn.cosh_exp, E2]
    field_simp
    ring
  have Q0 : 1 + y t ≠ 0 := by
    intro h
    rw [hcEq, h, zero_div] at hcosh
    exact hcosh rfl
  have hsech : I.fn .sech (U t) = 2 * I.exp (U t) * (1 + y t)⁻¹ := by
    rw [L.fn.sech_eq, hcEq, inv_div, div_eq_mul_inv]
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
  have hR₂ : P.powDefined (1 + y t) (-1 * env "n") := by
    rw [hn₁]; exact L.pow.int_defined _ _ Q0
  refine ⟨hy, mul_ne_zero Z0 h2e, hasDerivAt_const _ _,
    ⟨⟨⟨hF, h2e⟩, .inr (hj.symm ▸ hR₁)⟩, .inr hR₂⟩, ?_, ?_⟩
  · have hFval : exprValue I P (Function.update env "x" t)
        (if useExp then sechExponentialBody else rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.body) =
        I.exp (env "c" * (env "a" + env "b" * t) * I.ln (env "F")) * P.pow (I.fn .sech (U t)) (env "n") := by
      cases useExp <;> simp [sechExponentialBody, exprValue, U, Function.update, hpow _ _ hF,
        rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution,
        rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted,
        rubi06_07_07Rule021ExpTimesSechPowerClosedForm]
    change exprValue I P (Function.update env "x" t)
      (if useExp then sechExponentialBody else rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.body) = _
    rw [hFval, hj, hj₁, hn₁, hn, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, hsech,
      mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
    have hzj : y t ^ (j - 1) * y t = y t ^ j := by
      rw [← zpow_add_one₀ Z0, sub_add_cancel]
    calc
      _ = (2 : K) ^ n * (1 + y t) ^ (-n) * (I.exp A * y t ^ j) := by rw [hs]; ring
      _ = _ := by
        dsimp [C]
        rw [hn, L.pow.pow_int, ← hzj]
        field_simp
  · rw [hn]
    exact ⟨⟨L.pow.int_defined _ n two_ne_zero, he, hF⟩, h2e⟩

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution_holds_real : rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.HoldsForAllExponents .real :=
  sech_rational_substitution_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real
    ConstantBasePowerLaws.real.exp_int_mul ConstantBasePowerLaws.real.exp_ln

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution_holds_complex : rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution.HoldsForAllExponents .complex :=
  by
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    have hpow : ∀ u p, I.lnDefined u → P.pow u p = I.exp (p * I.ln u) := fun u p h => by
      change u ^ p = Complex.exp (p * Complex.log u)
      rw [Complex.cpow_def_of_ne_zero h, mul_comm]
    let r := rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution
    let F := sechExponentialBody
    have h : r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) F :=
      sech_rational_substitution_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex
        (fun a j => Complex.exp_int_mul a j) hpow true
    have hp := PrincipalValueLaws.complex
    have hh := holdsOnDomain_mono_of_conditions (r := r) (F := F)
      (D' := HasValueOffCuts I P .complex r.varyingVariables)
      (C' := ConditionHoldsWithPrincipalValues I P .complex) (by decide)
      (fun _ _ _ hF => definedWithPowers_of_hasValueOffCuts hp (by decide) hF)
      (fun _ hc c hm => conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues hp (by
        change c ∈ r.conditions at hm
        simp [r, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution] at hm
        rcases hm with rfl | rfl | rfl <;> decide) (hc c hm))
      (fun _ _ _ => hasValueOffCuts_of_definedWithPowers hp _) h
    change r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables)
      (ConditionHoldsWithPrincipalValues I P .complex) r.body
    change ∀ _ _, _ at hh ⊢
    intro env hc t hD
    have hF' : I.lnDefined (env "F") := by
      have hq := hc _ (List.mem_of_getElem? (i := 2) rfl)
      simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, sechCoordinateOrder, twiceSechSlope,
        sechExponentialRate, evalWithPowers] at hq
      exact hq.1.1
    have hS : ∀ᶠ v in 𝓝 t, HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" v) F :=
      hD.mono fun v hv => by
        simp [r, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution,
          rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm,
          HasValueOffCuts, F, sechExponentialBody, evalWithPowers, Function.update, hF'] at hv ⊢
        exact hv.2
    obtain ⟨hd, hh'⟩ := hh env hc t hS
    refine ⟨hd, fun Φ hΦ => (hh' Φ hΦ).imp_right fun hderiv => hderiv.congr_deriv ?_⟩
    simp [r, rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitution,
      rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm,
      F, sechExponentialBody, evalWithPowers, Function.update, hpow _ _ hF']

end OSR.Rubi
