module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule024AndUnreleasedRule019
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.QuadraticHypergeometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The discriminant square root as used in the printed substitutions. -/
def quadraticHypergeometricRoot : Expr :=
  .app2 .root (.app2 .sub (.pow (.var "b") (.int 2))
    (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))) (.int 2)

/-- The pullback of the hypergeometric cut, namely `1-z`. -/
def quadraticHypergeometricCut : Expr :=
  .app2 .div (.app2 .sub (.app2 .sub quadraticHypergeometricRoot (.var "b"))
    (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))
    (.app2 .mul (.int 2) quadraticHypergeometricRoot)

private theorem divided_nat_ne_int (n : ℕ) (hn : 0 < n) (h5 : n < 5) (j : ℤ) :
    (n : ℂ) / 5 ≠ j := by
  intro h
  have h' : (n : ℂ) = (j : ℂ) * 5 := (div_eq_iff (by norm_num)).1 h
  have h'' : (n : ℤ) = j * 5 := by exact_mod_cast h'
  omega

private def negativeDiscSample (s : String) : ℂ := if s = "p" then 1 / 5 else 1

private theorem negative_disc_sample_body (E : HeadInterpretation ℂ) :
    ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update negativeDiscSample "x" x)
      rubi01_02_01_01Rule024QuadraticPowerClosedForm.body := by
  have h : ContinuousAt (fun x : ℂ => 1 + x + x ^ 2) 0 := by fun_prop
  have near := h (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => 1 + x + x ^ 2) 0 ∈ Complex.slitPlane by
    simp))
  filter_upwards [near] with x hx
  change 1 + x + x ^ 2 ∈ Complex.slitPlane at hx
  simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm, negativeDiscSample,
    DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, hx]

/-- At `a = b = c = 1`, `p = 1/5` and `x = 0` the integrand is defined, but
its printed discriminant root has argument `-3`, on the root cut. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedForm_not_holds_off_all_cuts :
    ¬CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads rubi01_02_01_01Rule024QuadraticPowerClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_02_01_01Rule024QuadraticPowerClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) negativeDiscSample c := by
    have h3 := divided_nat_ne_int 3 (by decide) (by decide)
    have h4 := divided_nat_ne_int 4 (by decide) (by decide)
    norm_num at h3 h4
    norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedForm, negativeDiscSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.cpow_ofNat, mul_div_assoc, h3, h4]
  have bad := (h.2 E hE negativeDiscSample hc 0 (negative_disc_sample_body E)).1.self_of_nhds
  norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedForm, negativeDiscSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_ofNat] at bad

/-- The printed antiderivative on its complex discriminant and hypergeometric charts. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_02_01_01Rule024QuadraticPowerClosedForm with
  id := rubi01_02_01_01Rule024QuadraticPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_02_01_01Rule024QuadraticPowerClosedForm.conditions ++ [.ne quadraticHypergeometricRoot (.int 0)]
  offCutComplex := [quadraticHypergeometricCut] }

def rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads

/-- At `a = b = c = 1`, `p = 1/5` and `x = 0` the integrand is defined, but
its printed discriminant root has argument `-3`, on the root cut. -/
theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm_not_holds_off_all_cuts :
    ¬CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) negativeDiscSample c := by
    have h3 := divided_nat_ne_int 3 (by decide) (by decide)
    have h4 := divided_nat_ne_int 4 (by decide) (by decide)
    norm_num at h3 h4
    norm_num [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, negativeDiscSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.cpow_ofNat, mul_div_assoc, h3, h4]
  have bad := (h.2 E hE negativeDiscSample hc 0 (negative_disc_sample_body E)).1.self_of_nhds
  norm_num [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, negativeDiscSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_ofNat] at bad

/-- The printed antiderivative on its complex discriminant and hypergeometric charts. -/
def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm with
  id := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.conditions ++ [.ne quadraticHypergeometricRoot (.int 0)]
  offCutComplex := [quadraticHypergeometricCut] }

def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads

private theorem quadratic_chart_guards {E : HeadInterpretation ℂ} {env : String → ℂ}
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (.ne (.var "c") (.int 0)))
    (hp : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (.nint (.app2 .mul (.int 4) (.var "p"))))
    (hk : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (.ne quadraticHypergeometricRoot (.int 0))) :
    let D := env "b" ^ (2 : ℕ) - 4 * env "a" * env "c"
    env "c" ≠ 0 ∧ ¬IsNonpositiveInteger (env "p" + 1) ∧ D ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt D ≠ 0 := by
  simp [quadraticHypergeometricRoot, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, intValue?_eq_some_iff] at hk hc hp
  have hD : env "b" ^ (2 : ℕ) - 4 * env "a" * env "c" ∈ Complex.slitPlane := by
    rcases hk.1.2 with h | h
    · exact h
    · exact (hk.2 ((complex_sqrt_eq_zero _).2 h)).elim
  refine ⟨hc, not_isNonpositiveInteger_iff.mpr (fun j hj => ?_), hD, hk.2⟩
  exact hp (4 * (-(j : ℤ) - 1)) (by push_cast; linear_combination 4 * hj)

private theorem quadratic_chart (cs : List Condition)
    (hc : .ne (.var "c") (.int 0) ∈ cs)
    (hp : .nint (.app2 .mul (.int 4) (.var "p")) ∈ cs)
    (hk : .ne quadraticHypergeometricRoot (.int 0) ∈ cs) :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads
      { rubi01_02_01_01Rule024QuadraticPowerClosedForm with
        conditions := cs,
        offCutComplex := [quadraticHypergeometricCut] } .complex := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · apply branchCutsAreThin_of_hasNonzeroDerivativeNear
    intro env hs t _ e he
    simp only [List.mem_singleton] at he
    subst e
    obtain ⟨hc0, -, hD, hk0⟩ := quadratic_chart_guards (hs _ hc) (hs _ hp) (hs _ hk)
    let k := ComplexFunctions.sqrt (env "b" ^ (2 : ℕ) - 4 * env "a" * env "c")
    have defRoot := (hs _ hk).1
    simp [quadraticHypergeometricRoot, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.cpow_ofNat, hD, hk0] at defRoot
    constructor
    · apply Eventually.of_forall
      intro x
      simp [quadraticHypergeometricCut, quadraticHypergeometricRoot, DefinedWithPowers, evalWithPowers,
        PowerExtension.complexWithHeads, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        Complex.cpow_ofNat, hD, hk0, defRoot, rubi01_02_01_01Rule024QuadraticPowerClosedForm]
    · refine ⟨fun _ => -(2 * env "c") / (2 * k), Eventually.of_forall fun x => ⟨?_, ?_⟩⟩
      · have d := ((((hasDerivAt_id' x).const_mul (2 * env "c")).const_sub (k - env "b")).div_const (2 * k))
        simpa [quadraticHypergeometricCut, quadraticHypergeometricRoot, evalWithPowers,
          PowerExtension.complexWithHeads, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          Complex.cpow_ofNat, k, rubi01_02_01_01Rule024QuadraticPowerClosedForm] using d
      · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc0)) (mul_ne_zero (by norm_num) hk0)
  · intro env hs t hF
    obtain ⟨hc0, hp0, hD, hk0⟩ := quadratic_chart_guards (hs _ hc) (hs _ hp) (hs _ hk)
    have defRoot := (hs _ hk).1
    have K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads]) hE
    have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] = hypergeometric2F1 a b c z := H.head
    have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
      Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) a b c z := H.dom
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_02_01_01Rule024QuadraticPowerClosedForm.body [quadraticHypergeometricCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    have hQ := hF.mono fun _ h => h.1
    have hcut := hF.mono fun _ h => h.2.2
    simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm, DefinedWithPowers, evalWithPowers,
      K.pow_int _ 2, PowerExtension.complexWithHeads, Complex.cpow_ofNat] at hQ
    simp [quadraticHypergeometricCut, quadraticHypergeometricRoot, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.cpow_ofNat] at hcut
    change _ ∧ HasDerivAt _ (evalWithPowers _ _ _ (undefinedOnBranchCutsOf _ _)) _
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    have eD : env "b" ^ (2 : ℕ) + 4 * -env "a" * env "c" = env "b" ^ (2 : ℕ) - 4 * env "a" * env "c" := by ring
    have eB (c x k b : ℂ) : k - b + 2 * -c * x = k - b - 2 * c * x := by ring
    have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hexp : env "p" + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hp0 0
    simp [CalculusRule.awayFromBranchCuts, rubi01_02_01_01Rule024QuadraticPowerClosedForm, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      Complex.cpow_neg, Complex.cpow_one, hv, hd, ← sub_eq_add_neg, ← mul_neg, eD, eB, hD, hk0, h2, hm1, hexp]
    have hsq := Complex.cpow_ofNat_inv_pow (env "b" ^ (2 : ℕ) - 4 * env "a" * env "c") 2
    change ComplexFunctions.sqrt _ ^ (2 : ℕ) = _ at hsq
    generalize ComplexFunctions.sqrt (env "b" ^ (2 : ℕ) - 4 * env "a" * env "c") = k at *
    generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
    have arg (x : ℂ) : 1 - (b + k + 2 * c * x) / (2 * k) = (k - b - 2 * c * x) / (2 * k) := by
      field_simp
      ring
    have nearB := hcut.mono fun x hx => Complex.slitPlane_ne_zero hx
    have hQ1 := hQ.mono fun _ h => K.defined_of_eq_add_int (u := a + b * _ + c * _ ^ (2 : ℕ)) 1 h (by simp : p + 1 = _)
    have hcutZ : ∀ᶠ x in 𝓝 t, 1 - (b + k + 2 * c * x) / (2 * k) ∈ Complex.slitPlane :=
      hcut.mono fun x hx => by rw [arg]; exact hx
    constructor
    · refine ⟨⟨hQ1, hcut.mono (fun x hx => Or.inl (by simpa only [div_eq_mul_inv, mul_inv, mul_comm (2 : ℂ)⁻¹] using hx)), ?_⟩, ?_⟩
      · exact nearB.mono fun x hx => Or.inl fun h => hx (by simp [h])
      · exact hcutZ.mono fun x hx => .inl ⟨by ring, hp0, .inl (by simpa only [div_eq_mul_inv, mul_inv, mul_comm (2 : ℂ)⁻¹] using hx)⟩
    · have d := hasDerivAt_quadratic_hypergeometric2F1 (E := E) hk0 hsq hp0 hQ.self_of_nhds hcutZ.self_of_nhds
      refine d.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [arg]
      simp only [div_eq_mul_inv, mul_inv, neg_mul, inv_neg]
      ring

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.heads rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts .complex :=
  quadratic_chart _ (List.mem_of_getElem? (i := 3) rfl)
    (List.mem_of_getElem? (i := 0) rfl) (List.mem_of_getElem? (i := 5) rfl)

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.heads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts .complex :=
  quadratic_chart _ (List.mem_of_getElem? (i := 3) rfl)
    (List.mem_of_getElem? (i := 1) rfl) (List.mem_of_getElem? (i := 5) rfl)

private def positiveDiscSample (s : String) : ℂ :=
  if s = "a" then 2 else if s = "b" then 3 else if s = "p" then 1 / 5 else 1

private theorem positive_disc_sample_off_cut (E : HeadInterpretation ℂ) :
    ∀ᶠ x in 𝓝 (-3 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update positiveDiscSample "x" x)
      (undefinedOnBranchCutsOf rubi01_02_01_01Rule024QuadraticPowerClosedForm.body [quadraticHypergeometricCut]) := by
  have dQ : ContinuousAt (fun x : ℂ => 2 + 3 * x + x ^ 2) (-3) := by fun_prop
  have dB : ContinuousAt (fun x : ℂ => (1 - 3 - 2 * x) / 2) (-3) := by fun_prop
  have nearQ := dQ (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num [Complex.div_re])))
  have nearB := dB (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num [Complex.div_re])))
  filter_upwards [nearQ, nearB] with x hx hy
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  change 2 + 3 * x + x ^ 2 ∈ Complex.slitPlane at hx
  change (1 - 3 - 2 * x) / 2 ∈ Complex.slitPlane at hy
  norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedForm, quadraticHypergeometricCut, quadraticHypergeometricRoot,
    positiveDiscSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
    intValue?_eq_some_iff, complex_sqrt_one, Complex.one_mem_slitPlane, hx]
  norm_num at hy
  exact hy

/-- At `a = 2`, `b = 3`, `c = 1`, `p = 1/5`, `x = -3`, both the quadratic and
`1-z` equal 2 and the discriminant equals 1. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (-3 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.body rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨positiveDiscSample, ?_, positive_disc_sample_off_cut E⟩
  have h4 := divided_nat_ne_int 4 (by decide) (by decide)
  norm_num at h4
  have h3 := divided_nat_ne_int 3 (by decide) (by decide)
  norm_num at h3
  norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedFormAwayFromBranchCuts, rubi01_02_01_01Rule024QuadraticPowerClosedForm,
    quadraticHypergeometricRoot, positiveDiscSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.cpow_ofNat, intValue?_eq_some_iff, complex_sqrt_one,
    Complex.one_mem_slitPlane, mul_div_assoc, h4, h3]

/-- At `a = 2`, `b = 3`, `c = 1`, `p = 1/5`, `x = -3`, both the quadratic and
`1-z` equal 2 and the discriminant equals 1. -/
theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (-3 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.body rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨positiveDiscSample, ?_, positive_disc_sample_off_cut E⟩
  have h4 := divided_nat_ne_int 4 (by decide) (by decide)
  norm_num at h4
  norm_num [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm,
    quadraticHypergeometricRoot, positiveDiscSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.cpow_ofNat, intValue?_eq_some_iff, complex_sqrt_one,
    Complex.one_mem_slitPlane, mul_div_assoc, h4]

private def positiveDiscriminantCutSample (s : String) : ℂ :=
  if s = "a" then 2 else if s = "b" then 3 else if s = "p" then 1/5 else 1

/-- The shifted varying power has base `-1` at `x = 0`, although the input quadratic is `2`. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads rubi01_02_01_01Rule024QuadraticPowerClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_02_01_01Rule024QuadraticPowerClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) positiveDiscriminantCutSample c := by
    have h3 := divided_nat_ne_int 3 (by decide) (by decide)
    have h4 := divided_nat_ne_int 4 (by decide) (by decide)
    norm_num at h3 h4
    norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedForm, positiveDiscriminantCutSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.cpow_ofNat, mul_div_assoc, h3, h4]
  have hK : rubi01_02_01_01Rule024QuadraticPowerClosedForm.ConstantsAreOffCuts E positiveDiscriminantCutSample := by
    constants_off_cuts [rubi01_02_01_01Rule024QuadraticPowerClosedForm, positiveDiscriminantCutSample, complex_sqrt_one, Complex.cpow_two]
  have hQ : ∀ᶠ x : ℂ in 𝓝 0, 2 + 3*x + x^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 2 + 3*x + x^2) 0 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hF : ∀ᶠ x in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update positiveDiscriminantCutSample "x" x) rubi01_02_01_01Rule024QuadraticPowerClosedForm.body := by
    filter_upwards [hQ] with x hx
    simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm, positiveDiscriminantCutSample, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, sub_eq_add_neg, hx]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE positiveDiscriminantCutSample hK hc 0 hF).1.self_of_nhds
  norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedForm, positiveDiscriminantCutSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_ofNat, complex_sqrt_one, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Function.update] at bad
  obtain ⟨k, hk⟩ := bad.1.2
  apply divided_nat_ne_int 1 (by decide) (by decide) (k - 1)
  push_cast
  norm_num
  linear_combination hk


/-- The shifted varying power has base `-1` at `x = 0`, although the input quadratic is `2`. -/
theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) positiveDiscriminantCutSample c := by
    have h3 := divided_nat_ne_int 3 (by decide) (by decide)
    have h4 := divided_nat_ne_int 4 (by decide) (by decide)
    norm_num at h3 h4
    norm_num [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, positiveDiscriminantCutSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.cpow_ofNat, mul_div_assoc, h3, h4]
  have hK : rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.ConstantsAreOffCuts E positiveDiscriminantCutSample := by
    constants_off_cuts [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, positiveDiscriminantCutSample, complex_sqrt_one, Complex.cpow_two]
  have hQ : ∀ᶠ x : ℂ in 𝓝 0, 2 + 3*x + x^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 2 + 3*x + x^2) 0 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hF : ∀ᶠ x in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update positiveDiscriminantCutSample "x" x) rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.body := by
    filter_upwards [hQ] with x hx
    simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, positiveDiscriminantCutSample, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, sub_eq_add_neg, hx]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE positiveDiscriminantCutSample hK hc 0 hF).1.self_of_nhds
  norm_num [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, positiveDiscriminantCutSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_ofNat, complex_sqrt_one, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Function.update] at bad
  obtain ⟨k, hk⟩ := bad.1.2
  apply divided_nat_ne_int 1 (by decide) (by decide) (k - 1)
  push_cast
  norm_num
  linear_combination hk


end OSR.Rubi
