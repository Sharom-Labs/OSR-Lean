module

public import OSR.Rubi.Chapter01.Section01_03_04.ProofsQuarticTrinomialSquareRoot
import OSR.Rubi.Chapter01.Section01_03_04.ProofsRules012To016OfQuarticBinomialAndPolynomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexQuarticBinomialSquareRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PrincipalListedCuts
import OSR.Toolkit.QuarticTrinomialSquareRoot
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

/-!
# Quartic-trinomial square root with principal stationary roots

Use all three written stationary square roots even when the discriminant
lies on the negative real axis. The varying quartic and inverse-function
cuts are unchanged; the identities require only the squares of the
stationary roots.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-- Keep the inverse-function cuts and use the principal stationary square roots. -/
def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant : CalculusRule :=
  { rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate with
    id := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.id ++ "WithPrincipalDiscriminant"
    legacyId := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.legacyId
    description := "The written quartic closed form with principal stationary square roots"
    conditions := rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm.conditions }

def rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.heads : List HeadSemantics := []

/-- The local derivative is insensitive to where the stationary radicands lie relative to their cuts. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant_holds_complex :
    rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.HoldsForAllExponentsWithHeads rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.heads .complex := by
  refine principal_antiderivative_on_varying_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.heads]) (by decide +revert) ?_ ?_
  · intro E env hc t hF e he
    simp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF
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
      obtain ⟨hc, ⟨-, -, hm2⟩, a0, -, c0, d0, e0⟩ := hc
      simp only [Complex.zero_re] at hm2
      have hm : -1 * env "a" * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
      have k0 : 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c") ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (mt (complex_sqrt_eq_zero _).1 two_ne_zero)) (mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hm))
      filter_upwards [K.1] with v ⟨hu, hv⟩
      simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]
      read_rule
      simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
      sq, sr, true_or, true_and, and_true, or_self]
      norm_num
      exact ⟨.inl hu, ⟨(mt (complex_sqrt_eq_zero _).1 two_ne_zero),
        mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero (by simpa [neg_mul] using hm))⟩, hv⟩
    · have K := quartic_trinomial_square_root_varies (ε := -1) (t := t) (b := env "b") (k := 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c"))
        (ρ := ComplexFunctions.sqrt (-1 * env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (σ := (env "b" + -1 * ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (τ := (env "b" + ComplexFunctions.sqrt (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))) (by ring)
        (by linear_combination -complex_sqrt_sq (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) (by rw [complex_sqrt_sq]; ring) (by norm_num)
        (by rw [mul_pow, mul_pow, complex_sqrt_sq, complex_sqrt_sq]; ring) hc.2.2.1 hc.2.2.2.2.1 hu
      refine ⟨?_, K.2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one]⟩
      obtain ⟨hc, ⟨-, -, hm2⟩, a0, -, c0, d0, e0⟩ := hc
      simp only [Complex.zero_re] at hm2
      have hm : -1 * env "a" * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
      have k0 : 2 * ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (-1 * env "a" * env "c") ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (mt (complex_sqrt_eq_zero _).1 two_ne_zero)) (mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hm))
      filter_upwards [K.1] with v ⟨hu, hv⟩
      simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]
      read_rule
      simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
      sq, sr, true_or, true_and, and_true, or_self]
      norm_num
      exact ⟨.inl hu, ⟨(mt (complex_sqrt_eq_zero _).1 two_ne_zero),
        mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero (by simpa [neg_mul] using hm))⟩, hv⟩
  · intro E env hc t hF hC
    simp only [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF hC ⊢
    read_rule at hc hF hC ⊢
    obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
      sq, sr, ac, ad, fa, lt, true_or, true_and, and_true, or_self] at hc hF hC ⊢
    obtain ⟨hc, ⟨-, -, hm2⟩, a0, -, c0, d0, e0⟩ := hc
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
    have h2Int : (2 : ℂ) = ((2 : ℤ) : ℂ) := by norm_num
    simp only [h2Int, hm, two, d0, k0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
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
    simp only [neg_neg, one_mul, ← h2Int]

/-- At `a = d = e = 1`, `c = -1`, `b = 3i`, the discriminant is `-5` and the chart contains zero. -/
theorem rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant_instance_complex :
    let env : String → ℂ := fun s => if s = "b" then 3 * Complex.I else if s = "c" then -1 else 1
    (∀ c ∈ rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" 0) (undefinedOnBranchCutsOf rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.body rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant.offCutComplex) := by
  have k2 : ComplexFunctions.sqrt 2 ≠ 0 := mt (complex_sqrt_eq_zero _).1 (by norm_num)
  norm_num [rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormWithPrincipalDiscriminant, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, undefinedOnBranchCutsOf,
    Function.update, Complex.cpow_neg_one, Complex.cpow_natCast, intValue_complex_neg_one, intValue_complex_two, intValue_complex_four,
    complex_sqrt_one, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, k2, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
