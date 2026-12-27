module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SineConstantCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Cosecant normalization with an arbitrary exponent sum -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents`, with the condition in the older form: the power has a value off the cut only. -/
def rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers : CalculusRule :=
  { rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers"
    offCutComplex := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
      (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
      (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant normalization with independent exponents"
    conditions := [.or (.ne (.var "f") (.int 0)) (.defined (.pow (.app1 .sin (.var "e")) (.pow (.int 2) (.int (-1))))),
      .or (.ne (.app2 .mul (.var "a") (.var "f")) (.int 0)) (.defined (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.var "e")))) (.pow (.int 2) (.int (-1))))),
      .or (.ne (.app2 .mul (.var "c") (.var "f")) (.int 0)) (.defined (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.var "e")))) (.pow (.int 2) (.int (-1)))))] }

def rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.conditions rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.app2 .add (.var "m") (.var "n"))),
       ((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m")),
       ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.conditions F' rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.result rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env _ x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers, rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting] at hF ⊢
  slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting] at hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨g, z1, z2⟩ := hz
  obtain ⟨⟨d1, h1⟩, d2, h2⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have b0 := L.pow.ne_zero _ _ z1
  have d0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h1
  have c0 := L.pow.ne_zero _ _ h2
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have eb : b + a * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (a + b * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have ed : d + c * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (c + d * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have l1 := logarithmic_derivative_mul_sub_eq_zero m s0 a0 eb
    (u' := (I.cos (e + f * x)) * f) (v' := b * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := a * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have l2 := logarithmic_derivative_mul_sub_eq_zero n s0 c0 ed
    (u' := (I.cos (e + f * x)) * f) (v' := d * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := c * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have g0 := L.alg.ne_zero _ _ g
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  refine ⟨by grind, by grind, by linear_combination l1 + l2, ?_⟩
  field_simp

private theorem rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.conditions rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.body rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ u hu => ?_
  simp only [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers, List.mem_cons, List.not_mem_nil, or_false] at hu
  slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers] at hc
  have on_cut_condition (a b : ℂ) (h : b * env "f" ≠ 0 ∨
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "z" (a + b * Complex.sin (env "e"))) (.pow (.var "z") (.pow (.int 2) (.int (-1))))) := by
    refine sine_affine_varies_or_slit a b (env "e") (env "f") t ?_
    by_cases hbf : b * env "f" = 0
    · exact .inr ⟨hbf, slit_plane_of_half_power_defined E _ env (h.resolve_left (not_not_intro hbf))⟩
    · exact .inl (mul_ne_zero_iff.mp hbf)
  have hs : ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z := fun _ => rfl
  rcases hu with rfl | rfl | rfl
  · refine ⟨.of_forall fun w => by slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting], ?_⟩
    have h := on_cut_condition (0) (1) (by
      rcases hc.1 with h | h
      · exact .inl (by simpa using h)
      · right
        change DefinedWithPowers _ _ _ _ at h
        read_rule at h ⊢
        simpa [hs] using h)
    have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) =
        (0) + (1) * Complex.sin (env "e" + env "f" * w) := by
      slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting]
      simp [hs]
    simpa only [heq] using h
  · refine ⟨.of_forall fun w => by slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting], ?_⟩
    have h := on_cut_condition (env "b") (env "a") (by
      rcases hc.2.1 with h | h
      · exact .inl (by simpa using h)
      · right
        change DefinedWithPowers _ _ _ _ at h
        read_rule at h ⊢
        simpa [hs] using h)
    have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) =
        (env "b") + (env "a") * Complex.sin (env "e" + env "f" * w) := by
      slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting]
      simp [hs]
    simpa only [heq] using h
  · refine ⟨.of_forall fun w => by slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting], ?_⟩
    have h := on_cut_condition (env "d") (env "c") (by
      rcases hc.2.2 with h | h
      · exact .inl (by simpa using h)
      · right
        change DefinedWithPowers _ _ _ _ at h
        read_rule at h ⊢
        simpa [hs] using h)
    have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) =
        (env "d") + (env "c") * Complex.sin (env "e" + env "f" * w) := by
      slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting]
      simp [hs]
    simpa only [heq] using h

theorem rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.heads rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.heads]) rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers]))

private noncomputable def cosecantExponentSample : String → ℂ
  | "e" => ↑(Real.pi / 2)
  | "a" | "c" | "f" | "x" => 0
  | _ => 1

private theorem cosecant_independent_exponents_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := cosecantExponentSample
    let r := rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers, rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [cosecantExponentSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one,
    ComplexFunctions.csc, ← Complex.ofReal_sin, Real.sin_pi_div_two]

/-- Multiplying each cosecant base by sine does not constrain the sum of the two exponents. -/
def rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents : CalculusRule :=
  { rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers with
    id := "integration.rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents"
    conditions := [.or (.ne (.var "f") (.int 0)) (.offCutComplex (.app1 .sin (.var "e"))),
      .or (.ne (.app2 .mul (.var "a") (.var "f")) (.int 0)) (.offCutComplex (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.var "e"))))),
      .or (.ne (.app2 .mul (.var "c") (.var "f")) (.int 0)) (.offCutComplex (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.var "e")))))] }

noncomputable def rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents_holds_complex :
    rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.conditions) (by decide) (by simp [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers.heads])
    rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingIndependentExponents.withDefinedPowers_holds_complex

end OSR.Rubi
