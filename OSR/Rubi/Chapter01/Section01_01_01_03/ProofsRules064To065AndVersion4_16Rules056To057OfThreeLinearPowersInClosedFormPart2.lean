module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules064To065AndVersion4_16Rules056To057
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Complex
import OSR.Toolkit.ThreeAffineHypergeometric

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: complex counterexamples and branch-cut variants -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def coincidentAffineSample (n p : ℂ) (s : String) : ℂ :=
  if s = "n" then n else if s = "p" then p else if s = "e" then 3 else 1

private theorem eventually_const_add_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 (0 : ℂ), a + x ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun x : ℂ => a + x) 0 := by fun_prop
  exact h (Complex.isOpen_slitPlane.mem_nhds (by simpa using ha))

private theorem half_ne_intCast (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  have h2 : (1 : ℂ) = 2 * (k : ℂ) := by linear_combination 2 * h
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

private theorem coincident_affine_sample_defined (E : HeadInterpretation ℂ) (n p : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update (coincidentAffineSample n p) "x" z)
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.body := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have h3 : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  filter_upwards [eventually_const_add_mem_slitPlane h1, eventually_const_add_mem_slitPlane h3] with x hx hy
  simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, coincidentAffineSample,
    PowerExtension.complexWithHeads, hx, hy]

/-- With `a = b = c = d = f = m = 1`, `e = 3`, `n = (-1)`, `p = (-2)` and `x = 0`,
all three bases of the integrand are positive, but `b c - a d = 0` in the result. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := coincidentAffineSample (-1) (-2)
  have hc : ∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff, half_ne_intCast]
  have hF := coincident_affine_sample_defined E (-1) (-2)
  have bad := (h.2 E hE env hc 0 hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    K.pow_neg_one, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff] at bad

/-- With `a = b = c = d = f = m = 1`, `e = 3`, `n = (-1)`, `p = (-2)` and `x = 0`,
all three bases of the integrand are positive, but `b c - a d = 0` in the result. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := coincidentAffineSample (-1) (-2)
  have hc : ∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff, half_ne_intCast]
  have hF := coincident_affine_sample_defined E (-1) (-2)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE env (by constants_off_cuts [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample]) hc 0 hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    K.pow_neg_one, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff] at bad

/-- With `a = b = c = d = f = m = 1`, `e = 3`, `n = (1 / 2)`, `p = (-7 / 2)` and `x = 0`,
all three bases of the integrand are positive, but `b c - a d = 0` in the result. -/
theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule065ThreeLinearPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := coincidentAffineSample (1 / 2) (-7 / 2)
  have hc : ∀ c ∈ rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, coincidentAffineSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff, half_ne_intCast]
  have hF := coincident_affine_sample_defined E (1 / 2) (-7 / 2)
  have bad := (h.2 E hE env hc 0 hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, coincidentAffineSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    K.pow_neg_one, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff] at bad

/-- With `a = b = c = d = f = m = 1`, `e = 3`, `n = (1 / 2)`, `p = (-7 / 2)` and `x = 0`,
all three bases of the integrand are positive, but `b c - a d = 0` in the result. -/
theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule065ThreeLinearPowersClosedForm .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_not_holds_off_all_cuts

/-- The same coincident-factor counterexample applies to the version 4.16 formula. -/
theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm .complex :=
  rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_not_holds_off_all_cuts

/-- The 4.16 copy has the same zero affine determinant, even with principal values. -/
theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm .complex :=
  rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_not_holds_complex

/-- The same coincident-factor counterexample applies to the version 4.16 formula. -/
theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_not_holds_off_all_cuts

/-- The first determinant `bc-ad` in the hypergeometric argument. -/
def threeAffineD : Expr :=
  .app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

/-- The second determinant `be-af` in the hypergeometric argument. -/
def threeAffineDelta : Expr :=
  .app2 .sub (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.var "a") (.var "f"))

/-- The polynomial degree parameter `m+1` must not be a nonpositive integer. -/
def threeAffineParameter : Condition := .or (.nint (.var "m")) (.ge (.var "m") (.int 0))

/-- The pullback of the head cut as `Δ C/(D L) = 1-z`. -/
def threeAffineHypergeometricCut : Expr :=
  .app2 .div (.app2 .mul threeAffineDelta (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
    (.app2 .mul threeAffineD (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))

/-- The printed normalized form away from the pullback of the hypergeometric cut. -/
def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_03Rule065ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.conditions ++
    [.ne threeAffineD (.int 0), .ne threeAffineDelta (.int 0), threeAffineParameter]
  offCutComplex := [threeAffineHypergeometricCut] }

def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads

/-- The printed normalized form away from the pullback of the hypergeometric cut. -/
def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.conditions ++
    [.ne threeAffineD (.int 0), .ne threeAffineDelta (.int 0), threeAffineParameter]
  offCutComplex := [threeAffineHypergeometricCut] }

def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.heads

/-- The printed integral-power form away from the pullback of the hypergeometric cut. -/
def rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_03Rule064ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.conditions ++
    [.ne threeAffineD (.int 0), .ne threeAffineDelta (.int 0)]
  offCutComplex := [threeAffineHypergeometricCut] }

def rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads

/-- The printed integral-power form away from the pullback of the hypergeometric cut. -/
def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.conditions ++
    [.ne threeAffineD (.int 0), .ne threeAffineDelta (.int 0)]
  offCutComplex := [threeAffineHypergeometricCut] }

def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.heads

private theorem three_affine_parameter_regular {E : HeadInterpretation ℂ} {env : String → ℂ}
    (hm : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env threeAffineParameter) : ¬IsNonpositiveInteger (env "m" + 1) := by
  simp [threeAffineParameter, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff] at hm
  refine not_isNonpositiveInteger_iff.mpr fun k h => ?_
  rcases hm with hn | hp
  · exact hn (-(k : ℤ) - 1) (by push_cast; linear_combination h)
  · have hre := congrArg Complex.re h
    simp at hre
    rcases hp with hp | hp
    · linarith [hp.2, k.cast_nonneg (α := ℝ)]
    · rw [hp] at hre
      simp at hre
      linarith [k.cast_nonneg (α := ℝ)]

private theorem three_affine_guard_of_conditions {E : HeadInterpretation ℂ} {env : String → ℂ}
    (hc : ∀ c ∈ rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) :
    env "b" * env "c" - env "a" * env "d" ≠ 0 ∧
      env "b" * env "e" - env "a" * env "f" ≠ 0 ∧ ¬IsNonpositiveInteger (env "m" + 1) := by
  have hD := hc _ (List.mem_of_getElem? (i := 7) rfl)
  have hΔ := hc _ (List.mem_of_getElem? (i := 8) rfl)
  have hm := hc _ (List.mem_of_getElem? (i := 9) rfl)
  simp [threeAffineD, threeAffineDelta, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hD hΔ
  exact ⟨hD, hΔ, three_affine_parameter_regular hm⟩

private theorem frequently_three_affine_off_cut {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ}
    (hD : env "b" * env "c" - env "a" * env "d" ≠ 0)
    (hΔ : env "b" * env "e" - env "a" * env "f" ≠ 0)
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.body) :
    ∃ᶠ y in 𝓝 t, ∀ᶠ x in 𝓝 y, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x)
      (undefinedOnBranchCutsOf rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.body [threeAffineHypergeometricCut]) := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hsource := hF
  simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers] at hF
  have nearL := hF.2.mono fun _ h => K.ne_zero _ _ h
  have hf := frequently_one_sub_three_affine_hypergeometric_argument_mem_slitPlane hD hΔ nearL.self_of_nhds
  refine (hf.and_eventually ((eventually_eventually_nhds.2 hsource).and (eventually_eventually_nhds.2 nearL))).mono fun s hs => ?_
  obtain ⟨hs, hsF, hsL⟩ := hs
  have hB (v : ℂ) (hv : env "e" + env "f" * v ≠ 0) :=
    one_sub_three_affine_hypergeometric_argument (x := v) hD hv
  rw [hB s hsL.self_of_nhds] at hs
  have hcont : ContinuousAt (fun x : ℂ => (env "b" * env "e" - env "a" * env "f") * (env "c" + env "d" * x) /
    ((env "b" * env "c" - env "a" * env "d") * (env "e" + env "f" * x))) s := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact mul_ne_zero hD hsL.self_of_nhds
  have nearB := hcont (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [hsF, hsL, nearB] with v hvF hvL hvB
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  refine ⟨hvF, fun w hw => ?_⟩
  simp only [List.mem_singleton] at hw
  subst w
  simp [threeAffineHypergeometricCut,
    threeAffineD, threeAffineDelta, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, hD, hvL, hvB]

  exact hvB

theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.heads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts .complex := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc t hF
    obtain ⟨hD, hΔ, -⟩ := three_affine_guard_of_conditions hc
    exact frequently_three_affine_off_cut hD hΔ hF
  · intro env hc t hF
    have K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.heads, rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads]) hE
    have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] = hypergeometric2F1 a b c z := H.head
    have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
      Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) a b c z := H.dom
    obtain ⟨hD, hΔ, hm⟩ := three_affine_guard_of_conditions hc
    have hmp := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] at hmp
    change _ ∧ HasDerivAt _ (evalWithPowers _ _ _ (undefinedOnBranchCutsOf _ _)) _
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.body [threeAffineHypergeometricCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    have hsrc := hF.mono fun _ h => h.1
    have hcut := hF.mono fun _ h => h.2.2
    simp [rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers] at hsrc
    simp [threeAffineHypergeometricCut, threeAffineD, threeAffineDelta, evalWithPowers] at hcut
    simp [CalculusRule.awayFromBranchCuts, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts,
      rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hv, hd, Complex.cpow_neg, Complex.cpow_one,
      ← sub_eq_add_neg]
    clear hF
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n, env "p" = p at *
    have hm0 : m + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hm 0
    have nearL := hsrc.2.mono fun _ h => K.ne_zero _ _ h
    have hB (x : ℂ) (hx : e + f * x ≠ 0) := one_sub_three_affine_hypergeometric_argument (x := x) hD hx
    have hcutZ : ∀ᶠ x in 𝓝 t, 1 - (c * f - d * e) * (a + b * x) /
        ((b * c - a * d) * (e + f * x)) ∈ Complex.slitPlane := (hcut.and nearL).mono fun x hx => by rw [hB x hx.2]; exact hx.1
    have hA := hsrc.1.1.mono fun _ h => K.defined_of_eq_add_int 1 h (by simp : m + 1 = _)
    have hL := hsrc.2.mono fun _ h => K.defined_of_eq_add_int 1 h (by simp : p + 1 = _)
    have hden : ∀ᶠ x in 𝓝 t, ∃ k : ℤ, intValue? (-1 : ℂ) = some k ∧
        (k < 0 → b * c - a * d ≠ 0 ∧ e + f * x ≠ 0) :=
      nearL.mono fun x hx => ⟨-1, (intValue?_eq_some_iff _ _).mpr (by norm_num), fun _ => ⟨hD, hx⟩⟩
    constructor
    · refine ⟨⟨⟨⟨⟨hA, hsrc.1.2⟩, hL⟩, Or.inl ⟨(-1 : ℤ), (intValue?_eq_some_iff _ _).mpr (by norm_num), fun _ => ⟨hΔ, hm0⟩⟩⟩,
        hden.mono (fun _ h => Or.inl h), ?_⟩, hden.mono (fun _ h => Or.inl h), ?_⟩
      · exact hcut.mono fun x hx => Or.inl (by simpa only [div_eq_mul_inv, mul_inv, mul_comm (b * c - a * d)⁻¹] using hx)
      · exact hcutZ.mono fun x hx => .inr ⟨by ring, hm, .inl (by simpa only [div_eq_mul_inv, mul_inv, mul_comm (b * c - a * d)⁻¹] using hx)⟩
    · have main := hasDerivAt_three_affine_normalized_hypergeometric2F1 hmp hm hD hsrc.1.1.self_of_nhds
        hsrc.1.2.self_of_nhds hsrc.2.self_of_nhds hcutZ.self_of_nhds
      have dm := main.mul_const (((m + 1) * (b * e - a * f))⁻¹)
      refine (dm.congr_of_eventuallyEq (nearL.mono fun x hx => ?_)).congr_deriv ?_
      · dsimp only
        rw [hB x hx]
        simp only [div_eq_mul_inv, mul_inv, Complex.cpow_neg, mul_comm (b * c - a * d)⁻¹]
        ring
      · field_simp

theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.heads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts .complex := by
  have guard {E : HeadInterpretation ℂ} {env : String → ℂ}
      (hc : ∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
      env "b" * env "c" - env "a" * env "d" ≠ 0 ∧ env "b" * env "e" - env "a" * env "f" ≠ 0 ∧
        ¬IsNonpositiveInteger (env "m" + 1) := by
    have hD := hc _ (List.mem_of_getElem? (i := 9) rfl)
    have hΔ := hc _ (List.mem_of_getElem? (i := 10) rfl)
    have hm : ConditionHoldsWithPowers _ _ _ threeAffineParameter := hc _ (List.mem_of_getElem? (i := 3) rfl)
    simp [threeAffineD, threeAffineDelta, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hD hΔ
    exact ⟨hD, hΔ, three_affine_parameter_regular hm⟩
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc t hF
    obtain ⟨hD, hΔ, -⟩ := guard hc
    exact frequently_three_affine_off_cut hD hΔ hF
  · intro env hc t hF
    have K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.heads, rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads]) hE
    have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] = hypergeometric2F1 a b c z := H.head
    have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
      Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) a b c z := H.dom
    obtain ⟨hD, hΔ, hm⟩ := guard hc
    have hn := hc _ (List.mem_of_getElem? (i := 1) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff] at hn
    obtain ⟨k, hk⟩ := hn
    have hmp : env "m" + env "n" + env "p" + 2 = 0 := by
      have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation] using h
    change _ ∧ HasDerivAt _ (evalWithPowers _ _ _ (undefinedOnBranchCutsOf _ _)) _
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.body [threeAffineHypergeometricCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    have hsrc := hF.mono fun _ h => h.1
    have hcut := hF.mono fun _ h => h.2.2
    simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers] at hsrc
    simp [threeAffineHypergeometricCut, threeAffineD, threeAffineDelta, evalWithPowers] at hcut
    simp [CalculusRule.awayFromBranchCuts, rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts,
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hv, hd, Complex.cpow_neg, Complex.cpow_one,
      ← sub_eq_add_neg]
    clear hF
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n, env "p" = p at *
    have hm0 : m + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hm 0
    have nearL := hsrc.2.mono fun _ h => K.ne_zero _ _ h
    have hB (x : ℂ) (hx : e + f * x ≠ 0) := one_sub_three_affine_hypergeometric_argument (x := x) hD hx
    have hcutZ : ∀ᶠ x in 𝓝 t, 1 - (c * f - d * e) * (a + b * x) /
        ((b * c - a * d) * (e + f * x)) ∈ Complex.slitPlane := (hcut.and nearL).mono fun x hx => by rw [hB x hx.2]; exact hx.1
    have hA := hsrc.1.1.mono fun _ h => K.defined_of_eq_add_int 1 h (by simp : m + 1 = _)
    have hden : ∀ᶠ x in 𝓝 t, ∃ k : ℤ, intValue? (-1 : ℂ) = some k ∧
        (k < 0 → b * c - a * d ≠ 0 ∧ e + f * x ≠ 0) :=
      nearL.mono fun x hx => ⟨-1, (intValue?_eq_some_iff _ _).mpr (by norm_num), fun _ => ⟨hD, hx⟩⟩
    have hp : m + 1 = -p + ((-(k + 1) : ℤ) : ℂ) := by push_cast; linear_combination hmp - hk
    have hL' : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (e + f * x) (m + 1) :=      hsrc.2.mono fun x h => by
        apply K.defined_of_eq_add_int (u := e + f * x) (-(k + 1)) _ hp
        change e + f * x ∈ Complex.slitPlane ∨ e + f * x ≠ 0 ∧ ∃ j : ℤ, -p = j
        rcases h with h | ⟨h, j, hj⟩
        · exact .inl h
        · exact .inr ⟨h, -j, by simp [hj]⟩
    have hn1 : n + 1 = ((k + 1 : ℤ) : ℂ) := by push_cast; rw [hk]
    constructor
    · refine ⟨⟨⟨.inr ⟨hD, k, hk⟩, hA⟩, ⟨⟨.inr ⟨hΔ, k + 1, hn1⟩, hL'⟩, ?_⟩⟩,
          hden.mono (fun _ h => Or.inl h), ?_⟩
      · exact nearL.mono fun x hx => .inl ⟨-1, (intValue?_eq_some_iff _ _).mpr (by norm_num),
          fun _ => ⟨⟨hm0, fun h => (hΔ h).elim⟩, fun h => (hx h).elim⟩⟩
      · exact hcutZ.mono fun x hx => .inr ⟨by ring, hm, .inl (by
          simpa only [div_eq_mul_inv, mul_inv, mul_comm (b * c - a * d)⁻¹] using hx)⟩
    · have main := hasDerivAt_three_affine_normalized_hypergeometric2F1 hmp hm hD hsrc.1.1.self_of_nhds
        hsrc.1.2.self_of_nhds hsrc.2.self_of_nhds hcutZ.self_of_nhds
      have dm := main.mul_const (((m + 1) * (b * e - a * f))⁻¹)
      refine (dm.congr_of_eventuallyEq ((nearL.and hsrc.1.2).mono fun x hx => ?_)).congr_deriv ?_
      · dsimp only
        have hC := K.ne_zero _ _ hx.2
        rw [hB x hx.1]
        have eqL : p + 1 = ((-(k : ℤ)) : ℂ) - (m + 1) := by
          push_cast; linear_combination hmp - hk
        rw [eqL, Complex.cpow_sub _ _ hx.1, hn1, hk, ← Int.cast_neg]
        simp only [Complex.cpow_intCast, div_zpow, mul_zpow, zpow_neg, inv_div, inv_zpow,
          div_eq_mul_inv, mul_inv, mul_comm (b * c - a * d)⁻¹]
        rw [zpow_add_one₀ hΔ]
        simp only [inv_inv, mul_inv]
        have hc0 := zpow_ne_zero k hC
        have hl0 := zpow_ne_zero k hx.1
        generalize (c + d * x) ^ k = CP at *
        generalize (e + f * x) ^ k = LP at *
        field_simp [hc0, hl0]
      · field_simp

theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts.heads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts.heads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

private def distinctAffineSample (n p : ℂ) (s : String) : ℂ :=
  if s = "c" then 2 else if s = "n" then n else if s = "p" then p else if s = "e" then 3 else 1

/-- A point in the proved chart, with three positive bases and `1-z = 4/3`. -/
theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨distinctAffineSample (1 / 2) (-7 / 2), ?_, ?_⟩
  · norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts,
      rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, distinctAffineSample, threeAffineD, threeAffineDelta,
      threeAffineParameter, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, half_ne_intCast]
  · have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h2 : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h3 : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have hf : ContinuousAt (fun x : ℂ => 2 * (2 + x) / (3 + x)) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num
    have ht : (fun x : ℂ => 2 * (2 + x) / (3 + x)) 0 ∈ Complex.slitPlane := Or.inl (by norm_num [Complex.div_re])
    have near := hf (Complex.isOpen_slitPlane.mem_nhds ht)
    filter_upwards [eventually_const_add_mem_slitPlane h1, eventually_const_add_mem_slitPlane h2,
      eventually_const_add_mem_slitPlane h3, near] with x hx1 hx2 hx3 hx4
    have hx30 := Complex.slitPlane_ne_zero hx3
    change 2 * (2 + x) / (3 + x) ∈ Complex.slitPlane at hx4
    rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
    norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts,
      rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, distinctAffineSample, threeAffineD, threeAffineDelta,
      threeAffineHypergeometricCut, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hx1, hx2, hx3, hx30, hx4]

theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAwayFromBranchCuts.offCutComplex) :=
  rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAwayFromBranchCuts_applies_complex E

/-- A point in the proved chart, with three positive bases and `1-z = 4/3`. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨distinctAffineSample (-1) (-2), ?_, ?_⟩
  · norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts,
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, distinctAffineSample, threeAffineD, threeAffineDelta,
      threeAffineParameter, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h2 : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h3 : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have hf : ContinuousAt (fun x : ℂ => 2 * (2 + x) / (3 + x)) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num
    have ht : (fun x : ℂ => 2 * (2 + x) / (3 + x)) 0 ∈ Complex.slitPlane := Or.inl (by norm_num [Complex.div_re])
    have near := hf (Complex.isOpen_slitPlane.mem_nhds ht)
    filter_upwards [eventually_const_add_mem_slitPlane h1, eventually_const_add_mem_slitPlane h2,
      eventually_const_add_mem_slitPlane h3, near] with x hx1 hx2 hx3 hx4
    have hx30 := Complex.slitPlane_ne_zero hx3
    change 2 * (2 + x) / (3 + x) ∈ Complex.slitPlane at hx4
    rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
    norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts,
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, distinctAffineSample, threeAffineD, threeAffineDelta,
      threeAffineHypergeometricCut, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hx1, hx2, hx3, hx30, hx4]

theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAwayFromBranchCuts.offCutComplex) :=
  rubi01_01_01_03Rule064ThreeLinearPowersClosedFormAwayFromBranchCuts_applies_complex E

end OSR.Rubi
