module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules001To020
public import OSR.Toolkit.LocallyConstantBases
import OSR.FractionalPower.PrincipalValues.Refutations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter01.Section01_02_01_09.ProofsRules001To017OfPolynomialByRewriting -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.ResidualIntegrandValue

/-!
# A polynomial times powers of two quadratics, one of them a square, over ℂ

If `b² = 4 a c`, then `a + b x + c x²` is `(b + 2 c x)²/(4 c)`, and a locally constant factor can be taken out of the integral off the branch
cut of `b + 2 c x`. The printed rules lack the factor `Px` in the integral that remains.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- The sample of the two refutations: `Px = 2 + x`, and the integer part `k` is 0. -/
noncomputable def quadraticSquareSampleHeads (E : HeadInterpretation ℂ) : HeadInterpretation ℂ :=
  { E with fn := fun name xs => if name = "Px" then 2 + xs.headD 0 else 0
           fnDefined := fun _ _ => True }

theorem quadraticSquareSampleHeads_admits (E : HeadInterpretation ℂ) (hs : List HeadSemantics)
    (hE : E.Admits HeadSemantics.complex hs) : (quadraticSquareSampleHeads E).Admits HeadSemantics.complex hs := by
  intro h hm m he
  cases m <;> exact hE h hm _ he

/-- The coefficients of `√(1 + 2 x + x²) (1 + x + x²)` and of `√(1 + 2 x + x²) (1 + x²)`. -/
noncomputable def quadraticSquareSample (n : String) : ℂ := if n = "b" then 2 else if n = "p" then 1 / 2 else 1

/-- RUBI 1.2.1.9 #5 with the factor `Px`, which the printed rule lacks, in the integral that remains, away from the branch cut of
`b + 2 c x`. -/
def rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected : CalculusRule where
  id := rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.id ++ "AwayFromBranchCutsCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .mul (.int 4) (.var "c")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  priority := 202152
  description := "Rubi 4.17.3.0 1.2.1.9 #5, with Px in the integral that remains, away from the branch cut of b + 2 c x"
  provenance := rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.provenance

/-- The heads `rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected` uses, with their registered meanings. -/
def rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.heads : List HeadSemantics := []

theorem rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.conditions rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.conditions F' rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.result rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := hF.1.2
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (I.ext.fn "Px" [x] * P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * h5

theorem rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.conditions rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.body rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected] at hc'
  simp only [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected]⟩

/-- Off the branch cut of `b + 2 c x`. Instance: `a = c = 1`, `b = 2`, `p = 1/2`, `q = 1`, `k(1/2) = 0`, `Px = 2 + x`, and 1 for the other
coefficients, at `x = 1`. -/
theorem rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.heads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected.heads]) rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingAwayFromBranchCutsCorrected]))

/-- The printed rule fails over ℂ, because the integral that remains lacks the factor `Px`: take `Px = 2 + x`, `a = c = 1`, `b = 2`, `p = 1/2`,
`d = `e = f = q = 1` and `x = 1`: the integrand is 18 there, and the derivative of the printed result is 6. -/
theorem rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting_not_holds_off_all_cuts : ¬CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP := hE₀ Heads.isPolynomial (by simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.heads]) _ rfl
  have hE := quadraticSquareSampleHeads_admits E₀ _ hE₀
  have c1 : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 := by fun_prop
  have c2 : ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 1 := by fun_prop
  have hs : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
    c1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  have ne : ¬∃ k : ℤ, (1 / 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have : (1 : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; norm_num
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hc : ∀ c ∈ rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) quadraticSquareSample c := by
    simp only [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ConditionHoldsWithPowers]
    refine ⟨⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, (hP _ _).2 ?_⟩, ?_⟩
    · simp only [evalBodiesAsFunctionsWithPowers, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Function.update_self]
      exact ⟨Polynomial.C 2 + Polynomial.X, fun v => ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp [quadraticSquareSampleHeads, FieldInterpretation.withHeadInterpretation]⟩⟩
    simp [quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨by norm_num, fun k hk => ne ⟨k, by simpa using (intValue?_eq_some_iff _ _).1 hk⟩⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) (Function.update quadraticSquareSample "x" v) rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.body := by
    filter_upwards [hs, c2.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))] with v hv hr
    simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨⟨.inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hv⟩, .inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hr⟩
  have key := (InterpretationLaws.complexWithHeads (quadraticSquareSampleHeads E₀)).value_eq_factor_mul_residual_of_reductionHoldsAt (n := "I1") (by decide)
    (t := 1) hF ?_ (h.2 _ hE _ hc)
  · simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at key
    refine Complex.cpow_ne_zero_iff.2 (.inl (by norm_num)) (?_ : (1 + 2 + 1 : ℂ) ^ (2⁻¹ : ℂ) = 0)
    linear_combination (1 / 6) * key
  · simp [quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    refine DifferentiableAt.mul (DifferentiableAt.cpow_const (by fun_prop) (.inl (by norm_num))) (DifferentiableAt.inv (by fun_prop) (by norm_num))

/-- Even with principal complex constants, the integrand is 18 at `x = 1`
for the sample `Px = 2 + x`, whereas the printed result has derivative 6. -/
theorem rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting_not_holds_complex : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP := hE₀ Heads.isPolynomial (by simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.heads]) _ rfl
  have hE := quadraticSquareSampleHeads_admits E₀ _ hE₀
  have c1 : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 := by fun_prop
  have c2 : ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 1 := by fun_prop
  have hs : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
    c1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  have ne : ¬∃ k : ℤ, (1 / 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have : (1 : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; norm_num
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hc : ∀ c ∈ rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) quadraticSquareSample c := by
    simp only [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ConditionHoldsWithPowers]
    refine ⟨⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, (hP _ _).2 ?_⟩, ?_⟩
    · simp only [evalBodiesAsFunctionsWithPowers, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Function.update_self]
      exact ⟨Polynomial.C 2 + Polynomial.X, fun v => ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp [quadraticSquareSampleHeads, FieldInterpretation.withHeadInterpretation]⟩⟩
    simp [quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨by norm_num, fun k hk => ne ⟨k, by simpa using (intValue?_eq_some_iff _ _).1 hk⟩⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) (Function.update quadraticSquareSample "x" v) rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.body := by
    filter_upwards [hs, c2.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))] with v hv hr
    simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨⟨.inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hv⟩, .inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hr⟩
  have hK : rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting.ConstantsAreOffCuts (quadraticSquareSampleHeads E₀) quadraticSquareSample := by
    constants_off_cuts [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, quadraticSquareSample, quadraticSquareSampleHeads]
  have key := (InterpretationLaws.complexWithHeads (quadraticSquareSampleHeads E₀)).value_eq_factor_mul_residual_of_reductionHoldsAt (n := "I1") (by decide)
    (t := 1) hF ?_ (fun t ht => h.reduction_at ⟨rfl, rfl, rfl⟩ hE _ hK hc t ht)
  · simp [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting, quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at key
    refine Complex.cpow_ne_zero_iff.2 (.inl (by norm_num)) (?_ : (1 + 2 + 1 : ℂ) ^ (2⁻¹ : ℂ) = 0)
    linear_combination (1 / 6) * key
  · simp [quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    refine DifferentiableAt.mul (DifferentiableAt.cpow_const (by fun_prop) (.inl (by norm_num))) (DifferentiableAt.inv (by fun_prop) (by norm_num))

/-- RUBI 1.2.1.9 #6 with the factor `Px`, which the printed rule lacks, in the integral that remains, away from the branch cut of
`b + 2 c x`. -/
def rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected : CalculusRule where
  id := rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.id ++ "AwayFromBranchCutsCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .mul (.int 4) (.var "c")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "b", "c", "p", "d", "f", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  priority := 202153
  description := "Rubi 4.17.3.0 1.2.1.9 #6, with Px in the integral that remains, away from the branch cut of b + 2 c x"
  provenance := rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.provenance

/-- The heads `rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected` uses, with their registered meanings. -/
def rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.heads : List HeadSemantics := []

theorem rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.conditions rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.conditions F' rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.result rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := hF.1.2
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (I.ext.fn "Px" [x] * P.pow ((d + (f * (x) ^ 2))) (q)) * h5

theorem rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.conditions rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.body rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected] at hc'
  simp only [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected]⟩

/-- Off the branch cut of `b + 2 c x`. Instance: `a = c = 1`, `b = 2`, `p = 1/2`, `q = 1`, `k(1/2) = 0`, `Px = 2 + x`, and 1 for the other
coefficients, at `x = 1`. -/
theorem rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.heads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected.heads]) rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingAwayFromBranchCutsCorrected]))

/-- The printed rule fails over ℂ, because the integral that remains lacks the factor `Px`: take `Px = 2 + x`, `a = c = 1`, `b = 2`, `p = 1/2`,
`d = `f = q = 1` and `x = 1`: the integrand is 12 there, and the derivative of the printed result is 4. -/
theorem rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_not_holds_off_all_cuts : ¬CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP := hE₀ Heads.isPolynomial (by simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads]) _ rfl
  have hE := quadraticSquareSampleHeads_admits E₀ _ hE₀
  have c1 : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 := by fun_prop
  have c2 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 := by fun_prop
  have hs : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
    c1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  have ne : ¬∃ k : ℤ, (1 / 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have : (1 : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; norm_num
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hc : ∀ c ∈ rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) quadraticSquareSample c := by
    simp only [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ConditionHoldsWithPowers]
    refine ⟨⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, (hP _ _).2 ?_⟩, ?_⟩
    · simp only [evalBodiesAsFunctionsWithPowers, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Function.update_self]
      exact ⟨Polynomial.C 2 + Polynomial.X, fun v => ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp [quadraticSquareSampleHeads, FieldInterpretation.withHeadInterpretation]⟩⟩
    simp [quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨by norm_num, fun k hk => ne ⟨k, by simpa using (intValue?_eq_some_iff _ _).1 hk⟩⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) (Function.update quadraticSquareSample "x" v) rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.body := by
    filter_upwards [hs, c2.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))] with v hv hr
    simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨⟨.inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hv⟩, .inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hr⟩
  have key := (InterpretationLaws.complexWithHeads (quadraticSquareSampleHeads E₀)).value_eq_factor_mul_residual_of_reductionHoldsAt (n := "I1") (by decide)
    (t := 1) hF ?_ (h.2 _ hE _ hc)
  · simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at key
    refine Complex.cpow_ne_zero_iff.2 (.inl (by norm_num)) (?_ : (1 + 2 + 1 : ℂ) ^ (2⁻¹ : ℂ) = 0)
    linear_combination (1 / 4) * key
  · simp [quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    refine DifferentiableAt.mul (DifferentiableAt.cpow_const (by fun_prop) (.inl (by norm_num))) (DifferentiableAt.inv (by fun_prop) (by norm_num))

/-- Even with principal complex constants, the integrand is 12 at `x = 1`
for the sample `Px = 2 + x`, whereas the printed result has derivative 4. -/
theorem rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_not_holds_complex : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP := hE₀ Heads.isPolynomial (by simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads]) _ rfl
  have hE := quadraticSquareSampleHeads_admits E₀ _ hE₀
  have c1 : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 := by fun_prop
  have c2 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 := by fun_prop
  have hs : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
    c1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  have ne : ¬∃ k : ℤ, (1 / 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have : (1 : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; norm_num
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hc : ∀ c ∈ rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) quadraticSquareSample c := by
    simp only [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ConditionHoldsWithPowers]
    refine ⟨⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, (hP _ _).2 ?_⟩, ?_⟩
    · simp only [evalBodiesAsFunctionsWithPowers, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Function.update_self]
      exact ⟨Polynomial.C 2 + Polynomial.X, fun v => ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp [quadraticSquareSampleHeads, FieldInterpretation.withHeadInterpretation]⟩⟩
    simp [quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨by norm_num, fun k hk => ne ⟨k, by simpa using (intValue?_eq_some_iff _ _).1 hk⟩⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation (quadraticSquareSampleHeads E₀))
      (PowerExtension.complexWithHeads (quadraticSquareSampleHeads E₀)) (Function.update quadraticSquareSample "x" v) rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.body := by
    filter_upwards [hs, c2.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))] with v hv hr
    simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, quadraticSquareSample, quadraticSquareSampleHeads, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact ⟨⟨.inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hv⟩, .inl ⟨2, intValue?_two_complex, by norm_num⟩, .inl hr⟩
  have hK : rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.ConstantsAreOffCuts (quadraticSquareSampleHeads E₀) quadraticSquareSample := by
    constants_off_cuts [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, quadraticSquareSample, quadraticSquareSampleHeads]
  have key := (InterpretationLaws.complexWithHeads (quadraticSquareSampleHeads E₀)).value_eq_factor_mul_residual_of_reductionHoldsAt (n := "I1") (by decide)
    (t := 1) hF ?_ (fun t ht => h.reduction_at ⟨rfl, rfl, rfl⟩ hE _ hK hc t ht)
  · simp [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at key
    refine Complex.cpow_ne_zero_iff.2 (.inl (by norm_num)) (?_ : (1 + 2 + 1 : ℂ) ^ (2⁻¹ : ℂ) = 0)
    linear_combination (1 / 4) * key
  · simp [quadraticSquareSample, quadraticSquareSampleHeads, evalWithPowers, evalArgumentsWithPowers, exprValue,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    refine DifferentiableAt.mul (DifferentiableAt.cpow_const (by fun_prop) (.inl (by norm_num))) (DifferentiableAt.inv (by fun_prop) (by norm_num))

end OSR.Rubi
