module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_03_04.ProofsRules012To016OfQuarticBinomialAndPolynomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexQuarticBinomialSquareRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LogAbs
import OSR.Toolkit.QuarticTrinomialSquareRoot
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

/-!
# The square root of a quartic trinomial over a quartic binomial, over ℝ and ℂ

The closed form for `c d + a e = 0` and `a c < 0` holds over ℂ off the cuts of its inverse functions. Over ℝ it holds with a logarithm of an
absolute value in place of the inverse hyperbolic tangent, whose argument the printed rule lets pass `1`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, leave out the cuts of its inverse functions, and ask for values of the square roots of the coefficients. -/
def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm with
  id := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.conditions ++ [.defined (.app2 .root (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2)),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2)) (.var "x")) (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2)) (.var "x")) (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.int 2)))]
  description := "Antiderivative of the square root of a quartic trinomial over a quartic binomial, off the cuts of its inverse functions" }

def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    sq, sr, lt, true_or, true_and, and_true, or_self] at hc hF
  have hu := hF.mono fun v hv => hv.1
  rcases he with rfl | rfl
  · have K := quartic_trinomial_square_root_varies (ε := 1) (t := t) (b := env "b") (k := 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c"))
      (ρ := ComplexFunctions.sqrt (env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (σ := (env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (τ := (env "b" + -1 * ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (by ring)
      (by linear_combination -complex_sqrt_sq (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) (by rw [complex_sqrt_sq]; ring) (by norm_num)
      (by rw [mul_pow, mul_pow, complex_sqrt_sq, complex_sqrt_sq]; ring) hc.2.2.1 hc.2.2.2.2.1 hu
    refine ⟨?_, K.2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one]⟩
    obtain ⟨hc, ⟨-, -, hm2⟩, a0, -, c0, d0, -, ⟨hd1, hb1⟩, -, hb2⟩ := hc
    simp only [Complex.zero_re] at hm2
    have hm : -1 * env "a" * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
    have k0 : 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c") ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (mt (complex_sqrt_eq_zero _).1 two_ne_zero)) (mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hm))
    filter_upwards [K.1] with v ⟨hu, hv⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    sq, sr, true_or, true_and, and_true, or_self]
    exact ⟨⟨⟨hd1, hb1⟩, hd1⟩, ⟨⟨.inl two_mem_slitPlane, .inl hm⟩, .inl hu⟩, mul_ne_zero k0 hv⟩
  · have K := quartic_trinomial_square_root_varies (ε := -1) (t := t) (b := env "b") (k := 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c"))
      (ρ := ComplexFunctions.sqrt (-1 * env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (σ := (env "b" + -1 * ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (τ := (env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (by ring)
      (by linear_combination -complex_sqrt_sq (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) (by rw [complex_sqrt_sq]; ring) (by norm_num)
      (by rw [mul_pow, mul_pow, complex_sqrt_sq, complex_sqrt_sq]; ring) hc.2.2.1 hc.2.2.2.2.1 hu
    refine ⟨?_, K.2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one]⟩
    obtain ⟨hc, ⟨-, -, hm2⟩, a0, -, c0, d0, -, ⟨hd1, hb1⟩, -, hb2⟩ := hc
    simp only [Complex.zero_re] at hm2
    have hm : -1 * env "a" * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
    have k0 : 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c") ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (mt (complex_sqrt_eq_zero _).1 two_ne_zero)) (mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hm))
    filter_upwards [K.1] with v ⟨hu, hv⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    sq, sr, true_or, true_and, and_true, or_self]
    exact ⟨⟨⟨hd1, hb2⟩, hd1⟩, ⟨⟨.inl two_mem_slitPlane, .inl hm⟩, .inl hu⟩, mul_ne_zero k0 hv⟩

/-- Instance: `a = -1`, `b = d = 1`, `c = e = 2`, at `x = 1 + i`. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm]) (by simp [AllHeadsHaveMeaning, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    sq, sr, ac, ad, fa, lt, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hm2⟩, a0, -, c0, d0, -, ⟨hd1, hb1⟩, -, hb2⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "a" * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hk : (2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c")) ^ 2 = -8 * env "a" * env "c" := by
    rw [mul_pow, mul_pow, complex_sqrt_sq, complex_sqrt_sq]; ring
  have k0 : 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c") ≠ 0 := fun h0 =>
    mul_ne_zero (mul_ne_zero (by norm_num : (-8 : ℂ) ≠ 0) a0) c0 (by rw [← hk, h0]; ring)
  have hq := complex_sqrt_sq (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
  have h1 := complex_sqrt_sq (env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))
  have h2 := complex_sqrt_sq (-1 * env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))
  generalize ComplexFunctions.sqrt (env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) = ρ₁ at *
  generalize ComplexFunctions.sqrt (-1 * env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) = ρ₂ at *
  generalize ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c") = q at *
  generalize 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c") = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have two := two_mem_slitPlane
  simp only [hm, two, hd1, hb1, hb2, d0, k0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨h1, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨g1, g2⟩ := hC.self_of_nhds
  have hh := hF.self_of_nhds
  have r0 := g1.1.2
  have hU : HasDerivAt (fun v : ℂ => a + b * v ^ 2 + c * v ^ 4) (2 * b * t + 4 * c * t ^ 3) t := by
    refine (((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul c)).congr_deriv ?_
    push_cast; ring
  obtain ⟨-, W', hW, e2⟩ := hasDerivAt_complex_sqrt_of_mem_slitPlane hU (hh.1.resolve_right fun h => r0 ((complex_sqrt_eq_zero _).2 h))
  have hr := complex_sqrt_sq (a + b * t ^ 2 + c * t ^ 4)
  obtain ⟨m0, sum⟩ := quartic_trinomial_square_root_sum (σ := b + q) (τ := b + -1 * q) (b := b) (by ring) hc a0 d0 r0 hr hh.2
  have D1 := hasDerivAt_quartic_trinomial_square_root_term (U := Complex.slitPlane) (d := d) (by simp [Complex.slitPlane]) hasDerivAt_complex_arctan_one_add_one_mul_sq
    (σ := b + q) (τ := b + -1 * q) (b := b) (by ring) (by linear_combination -hq) (by rw [h1, one_mul]) (by norm_num) hk a0 c0 d0 hW r0 hr e2 m0
    (by rw [one_mul]; exact g1.2)
  have D2 := hasDerivAt_quartic_trinomial_square_root_term (U := Complex.slitPlane) (d := d) (by simp [Complex.slitPlane]) hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq
    (σ := b + -1 * q) (τ := b + q) (b := b) (by ring) (by linear_combination -hq) (ρ := ρ₂) (by rw [h2]; ring) (by norm_num) hk a0 c0 d0 hW r0 hr e2 m0 g2.2
  refine ((D1.fun_add D2).congr_deriv sum).congr_of_eventuallyEq (.of_forall fun v => ?_)
  dsimp only
  rw [neg_neg, one_mul]

open OSR.Calculus in
/-- `rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.withConstantsOffCut with id := "integration.rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads

theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads]) rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

/-- `√9 = 3` over ℂ. -/
private theorem complex_sqrt_nine_eq : ComplexFunctions.sqrt (9 : ℂ) = 3 := by
  rw [show (9 : ℂ) = ((9 : ℝ) : ℂ) by norm_num, complex_sqrt_ofReal (by norm_num), show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  norm_num

/-- At `a = -1`, `b = d = 1`, `c = e = 2` the conditions of the variant hold, and the integrand is defined near `x = 1`. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "a" then -1 else if s = "c" then 2 else if s = "e" then 2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "a" then -1 else if s = "c" then 2 else if s = "e" then 2 else 1) "x" v) rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  constructor
  · simp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_two_iff,
    sq, sr, lt, true_or, true_and]
    norm_num [complex_sqrt_nine_eq, Complex.mem_slitPlane_iff]
  · dsimp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    sr, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + v ^ 2 + 2 * v ^ 4) 1 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + 2 * v ^ 4) 1 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (1 + 2 * 1 ^ 4 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨.inl h1, h2⟩

/-- The variant leaves something: with `a = -1`, `b = d = 1`, `c = e = 2`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The argument of the printed `arctanh` at `a = -1`, `b = d = 1`, `c = e = 2` and `x = 1`, for `r = √2`. -/
private theorem quartic_trinomial_sample_argument {K : Type} [Field K] [CharZero K] {r : K} (h : r ^ 2 = 2) :
    r * 1 * (1 + 3 + 2 * 2 * 1 ^ 2) * (2 * r * r * r)⁻¹ = 2 := by
  have r0 : r ≠ 0 := fun h0 => by simp [h0] at h
  field_simp
  linear_combination -4 * h

/-- The printed rule fails over ℝ at `a = -1`, `b = d = 1`, `c = e = 2` and `x = 1`: the integrand is `√2/3`, and the argument of the printed
`arctanh` is 2. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm_not_holds_real : ¬rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  have sr (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then -1 else if s = "c" then 2 else if s = "e" then 2 else 1) 1 ?_ ?_ fun h => ?_
  · norm_num [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, sr, Real.rpow_ofNat, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_four_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + v ^ 2 + 2 * v ^ 4) 1 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num))] with v h1
    exact ⟨⟨.inl ⟨2, rfl, by norm_num⟩, h1.le⟩, (by positivity : (0 : ℝ) < 1 + 2 * v ^ 4).ne'⟩
  · dsimp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr] at h
    change √(-1 * 1 + √(1 ^ (2 : ℝ) + -1 * 4 * -1 * 2)) * 1 * (1 + √(1 ^ (2 : ℝ) + -1 * 4 * -1 * 2) + 2 * 2 * 1 ^ (2 : ℝ)) *
      (2 * √2 * √(-1 * -1 * 2) * √(-1 + 1 * 1 ^ (2 : ℝ) + 2 * 1 ^ (4 : ℝ))) ^ (-1 : ℝ) < 1 at h
    simp only [Real.rpow_neg_one, Real.rpow_ofNat] at h
    have h9 : √(1 ^ 2 + -1 * 4 * -1 * 2 : ℝ) = 3 := by rw [show (1 ^ 2 + -1 * 4 * -1 * 2 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [h9, show (-1 * 1 + 3 : ℝ) = 2 by norm_num, show (-1 * -1 * 2 : ℝ) = 2 by norm_num, show (-1 + 1 * 1 ^ 2 + 2 * 1 ^ 4 : ℝ) = 2 by norm_num,
      quartic_trinomial_sample_argument (Real.sq_sqrt (by norm_num))] at h
    norm_num at h

/-- The printed rule fails over ℂ at the same point as over ℝ: the argument of the printed `arctanh` is on its branch cut. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then -1 else if s = "c" then 2 else if s = "e" then 2 else 1) 1 (fun c hc => (rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).1 c (List.mem_append_left _ hc)) (rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_ofNat] at h
  rw [show (1 ^ 2 + -1 * 4 * -1 * 2 : ℂ) = 9 by norm_num, complex_sqrt_nine_eq, show (-1 * 1 + 3 : ℂ) = 2 by norm_num, show (-1 * -1 * 2 : ℂ) = 2 by norm_num,
    show (-1 + 1 * 1 ^ 2 + 2 * 1 ^ 4 : ℂ) = 2 by norm_num, quartic_trinomial_sample_argument (complex_sqrt_sq 2)] at h
  norm_num [Complex.mem_slitPlane_iff] at h

/-- Principal complex values of the constant roots do not remove the varying arctanh cut. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm_not_holds_complex : ¬rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "c" then 2 else if s = "e" then 2 else 1
  have hK : rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, env, Complex.cpow_two, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Complex.mem_slitPlane_iff,
      show (1 + 4 * 2 : ℂ) = 9 by norm_num, complex_sqrt_nine_eq] <;> norm_num
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK 1 (fun c hc => (rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).1 c (List.mem_append_left _ hc)) (rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [env, pr, sq, Complex.cpow_neg_one, Complex.cpow_ofNat, String.reduceEq, ite_true, ite_false] at h
  rw [show (1 ^ 2 + -1 * 4 * -1 * 2 : ℂ) = 9 by norm_num, complex_sqrt_nine_eq, show (-1 * 1 + 3 : ℂ) = 2 by norm_num, show (-1 * -1 * 2 : ℂ) = 2 by norm_num,
    show (-1 + 1 * 1 ^ 2 + 2 * 1 ^ 4 : ℂ) = 2 by norm_num, quartic_trinomial_sample_argument (complex_sqrt_sq 2)] at h
  norm_num [Complex.mem_slitPlane_iff] at h

/-- Continue the inverse hyperbolic tangent past `±1` by the logarithm of an absolute value. -/
def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected : CalculusRule := { rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm with
  id := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.id ++ "RealLogarithmCorrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .root (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.var "d")) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2)) (.var "x")) (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.var "d")) (.int (-1)))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2)) (.var "x")) (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 2)) (.var "x")) (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))) (.int (-1)))))))))
  description := "Antiderivative of the square root of a quartic trinomial over a quartic binomial, with a real logarithm" }

def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = d = 1`, `c = e = 2`, at `x = 1`. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected_holds_real : rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.HoldsForAllExponentsWithHeads rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  dsimp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormRealLogarithmCorrected, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have pn : ∀ u, (PowerExtension.realWithHeads E).powDefined u (-1) ↔ ¬u = 0 := fun u => (root_quadratic_readings_real).2.1 u
  have toInt : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).toInt? u = intValue? u := fun _ => rfl
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real] at ⊢
  simp only [ar, ad, sq, sr, realWithHeads_lt,
    and_true] at hc hF ⊢
  obtain ⟨hc, ac0, a0, -, c0, d0, -⟩ := hc
  have m1 : 0 < -1 * env "a" * env "c" := by linarith
  have d1 : 0 < env "b" ^ 2 + -1 * 4 * env "a" * env "c" := by nlinarith [sq_nonneg (env "b")]
  have hq := Real.sq_sqrt d1.le
  have q0 := Real.sqrt_pos.2 d1
  have near := hF.eventually_nhds.mono fun v hv => (⟨quartic_trinomial_pos_of_eventually_nonneg a0 (by linarith) (hv.mono fun u hu => hu.1), hv.self_of_nhds.2⟩ :
    0 < env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 ∧ ¬env "d" + env "e" * v ^ 4 = 0)
  have b1 : 0 ≤ env "b" + √(env "b" ^ 2 + -1 * 4 * env "a" * env "c") := by nlinarith
  have b2 : 0 ≤ -1 * env "b" + √(env "b" ^ 2 + -1 * 4 * env "a" * env "c") := by nlinarith
  have hk : (2 * √2 * √(-1 * env "a" * env "c")) ^ 2 = -8 * env "a" * env "c" := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt m1.le]; ring
  have k0 : 2 * √2 * √(-1 * env "a" * env "c") ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
  have h1 := Real.sq_sqrt b1
  have h2 := Real.sq_sqrt b2
  have two : (0 : ℝ) ≤ 2 := by norm_num
  have key := fun v (hv : 0 < env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 ∧ ¬env "d" + env "e" * v ^ 4 = 0) =>
    real_quartic_trinomial_square_root (by linear_combination hq) h1 h2 hk hc a0 c0 d0 hv.1 hv.2
  generalize √(env "b" + √(env "b" ^ 2 + -1 * 4 * env "a" * env "c")) = ρ₁ at *
  generalize √(-1 * env "b" + √(env "b" ^ 2 + -1 * 4 * env "a" * env "c")) = ρ₂ at *
  generalize √(env "b" ^ 2 + -1 * 4 * env "a" * env "c") = q at *
  generalize 2 * √2 * √(-1 * env "a" * env "c") = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2, rfl, near.mono fun v hv => ?_⟩
  obtain ⟨n1, n2, -⟩ := key v hv
  have u0 := hv.1.le
  have w1 := (Real.sqrt_pos.2 hv.1).ne'
  simp only [two, m1.le, d1.le, b1, b2, u0, n1, n2, d0, k0, w1, mul_eq_zero, inv_eq_zero, ne_eq, not_false_eq_true, or_self, and_self]

end OSR.Rubi
