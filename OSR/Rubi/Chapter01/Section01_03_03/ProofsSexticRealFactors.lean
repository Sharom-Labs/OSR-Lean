module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedSexticPower
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_03_03.ProofsSexticRealZero
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # Factoring a constrained sextic over ℝ -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Polynomial Filter Topology

local notation "𝕀" E => FieldInterpretation.real.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.realWithHeads E
local notation "factorsRule" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors
local notation "original" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting

/-- A real cube root exists for every `a² d`, including negative values and zero. -/
theorem exists_sextic_real_linear_coefficient (a d : ℝ) : ∃ k : ℝ, k ^ 3 = a ^ 2 * d := by
  have hpos (y : ℝ) (hy : 0 ≤ y) : (y ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  by_cases h : 0 ≤ a ^ 2 * d
  · exact ⟨_, hpos _ h⟩
  · refine ⟨-((-(a ^ 2 * d)) ^ ((3 : ℝ)⁻¹)), ?_⟩
    rw [neg_pow, hpos _ (by linarith [lt_of_not_ge h])]
    ring

private theorem sextic_real_two_factors (q : ℝ[X]) (x k : ℝ)
    (hd : q.natDegree = 6) (h1 : q.coeff 1 = 0) (h5 : q.coeff 5 = 0)
    (h2 : q.coeff 2 ^ 2 = 3 * q.coeff 0 * q.coeff 4)
    (h3 : q.coeff 2 ^ 3 = 27 * q.coeff 0 ^ 2 * q.coeff 6)
    (hk : k ^ 3 = q.coeff 0 ^ 2 * q.coeff 3) :
    let u := q.coeff 0 + q.coeff 2 * x ^ 2 / 3
    (u + k * x) * (u ^ 2 - u * (k * x) + (k * x) ^ 2) = q.coeff 0 ^ 2 * q.eval x := by
  let u := q.coeff 0 + q.coeff 2 * x ^ 2 / 3
  have hsplit (u y : ℝ) : (u + y) * (u ^ 2 - u * y + y ^ 2) = u ^ 3 + y ^ 3 := by ring
  change (u + k * x) * (u ^ 2 - u * (k * x) + (k * x) ^ 2) = _
  simp only [hsplit, mul_pow, hk]
  rw [eval_eq_sum_range' (n := 7) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    h1, h5, zero_mul, add_zero, u]
  field_simp
  linear_combination 9 * q.coeff 0 * x ^ 4 * h2 + x ^ 6 * h3 + 27 * x ^ 3 * hk


private theorem sextic_real_linear_coefficient_read (E : HeadInterpretation ℝ) (ρ : String → ℝ)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (sexticRealFn E "Q6")) :
    ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ sexticLinearCoefficientCondition ↔
      ρ "k" ^ 3 = (sexticRealPolynomial E).coeff 0 ^ 2 * (sexticRealPolynomial E).coeff 3 := by
  have c0 : DefinedWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) ∧ _ := sextic_real_coeff E hC hf 0 ρ
  have c3 : DefinedWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 3) ∧ _ := sextic_real_coeff E hC hf 3 ρ
  change _ ∧ evalWithPowers _ _ _ (sexticCoeff 0) = _ at c0
  change _ ∧ evalWithPowers _ _ _ (sexticCoeff 3) = _ at c3
  simp only [sexticLinearCoefficientCondition]
  simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
      Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
      Int.cast_neg, sextic_real_pow_three, sextic_real_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
      dite_true, dite_false]
  constructor
  · intro h
    simpa only [c0.2, c3.2] using h.2.2
  · intro h
    refine ⟨.inl ⟨3, by simp, by omega⟩, ⟨⟨c0.1, .inl ⟨2, by simp, by omega⟩⟩, c3.1⟩, ?_⟩
    rwa [c0.2, c3.2]

private theorem sextic_real_quadratic_read (E : HeadInterpretation ℝ) (ρ : String → ℝ) (x w : ℝ) (e : Expr)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (sexticRealFn E "Q6"))
    (hw : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) e)
    (hv : evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) e = w) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic e) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic e) =
        (sexticRealPolynomial E).coeff 0 + (sexticRealPolynomial E).coeff 2 * x ^ 2 / 3 + w * ρ "k" * x := by
  have c0 : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 0) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 0) = _ := sextic_real_coeff E hC hf 0 _
  have c2 : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 2) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 2) = _ := sextic_real_coeff E hC hf 2 _
  simp only [sexticQuadratic]
  simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
      Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
      Int.cast_neg, sextic_real_pow_three, sextic_real_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
      dite_true, dite_false]
  exact ⟨⟨⟨c0.1, ⟨c2.1, .inl ⟨2, by simp, by omega⟩⟩, by norm_num⟩, hw⟩, by rw [c0.2, c2.2, hv]⟩


private theorem sextic_real_factor_power_identity (E : HeadInterpretation ℝ) {a u v q p : ℝ} {j : ℤ}
    (ha : a ≠ 0) (hp : p = j) (h : u * v = a ^ 2 * q) :
    (𝕡 E).pow a (-2 * p) * ((𝕡 E).pow u p * (𝕡 E).pow v p) = (𝕡 E).pow q p := by
  let K := PowerDerivativeLaws.realWithHeads E
  rw [hp, ← show ((-2 * j : ℤ) : ℝ) = -2 * j by push_cast; ring]
  simp only [K.pow_int]
  rw [← mul_zpow, h, mul_zpow, ← zpow_natCast, ← zpow_mul, ← mul_assoc, ← zpow_add₀ ha]
  simp

/-- Over ℝ the original nonzero domain suffices for both powered factors. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors.heads factorsRule .real := by
  change AllHeadsHaveMeaning HeadSemantics.real rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads ∧ _
  let hs := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads,
    isPolynomial, polynomialCoefficient, polynomialDegree], ?_⟩
  intro E hE
  have hE' : E.Admits HeadSemantics.real hs := hE
  have hP := hE' isPolynomial (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hC := hE' polynomialCoefficient (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hX := hE' polynomialDegree (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  let K := PowerDerivativeLaws.realWithHeads E
  change ReductionHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (factorsRule).conditions (factorsRule).body
    (factorsRule).result (factorsRule).integrals
  intro ρ hc t hF
  have hOrig (c) (hc' : c ∈ (original).conditions) := hc c (List.mem_append_left _ hc')
  obtain ⟨j, hj⟩ := (hOrig (.int (.var "p")) (List.mem_cons_self ..)).2
  have hp : ρ "p" = j := (𝕀 E).toInt?_eq _ _ |>.1 hj
  let q := sexticRealPolynomial E
  let a := q.coeff 0
  let b := q.coeff 2
  obtain ⟨hf, hn, h1, h5, h2, h3⟩ := sextic_real_guards E ρ hP hC hX hOrig
  have hc0 (s : String → ℝ) : DefinedWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 0) ∧
      evalWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 0) = a := sextic_real_coeff E hC hf 0 s
  have ha : a ≠ 0 := by
    have h := hc (.ne (sexticCoeff 0) (.int 0)) (List.mem_append_right _ (by simp))
    simpa only [ConditionHoldsWithPowers, (hc0 ρ).2, evalWithPowers, Int.cast_zero] using h.2.2
  have hk := (sextic_real_linear_coefficient_read E ρ hC hf).1
    (hc sexticLinearCoefficientCondition (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  let u := fun x : ℝ => a + b * x ^ 2 / 3
  let f := fun x : ℝ => u x + ρ "k" * x
  let g := fun x : ℝ => u x ^ 2 - u x * (ρ "k" * x) + (ρ "k" * x) ^ 2
  have fact (x : ℝ) : f x * g x = a ^ 2 * E.fn "Q6" [x] := by
    have h := sextic_real_two_factors q x (ρ "k") hn h1 h5 h2 h3 hk
    have eq := polynomialOfFunction_eval hf x
    change q.eval x = E.fn "Q6" [x] at eq
    simpa [f, g, u, a, b, eq] using h
  let i := (factorsRule).integrals.head (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors])
  have read (x : ℝ) := sextic_real_quadratic_read E ρ x 1 (.int 1) hC hf trivial (by simp [evalWithPowers])
  have read₁ (x : ℝ) : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic (.int 1)) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic (.int 1)) = f x := by
    simpa [f, u, a, b] using read x
  have read₂ (x : ℝ) : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) sexticConjugateProduct ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) sexticConjugateProduct = g x := by
    let s := Function.update ρ "x" x
    have c₀ := hc0 s
    have c₂ : DefinedWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 2) ∧
      evalWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 2) = b := sextic_real_coeff E hC hf 2 s
    change DefinedWithPowers (𝕀 E) (𝕡 E) s sexticConjugateProduct ∧
      evalWithPowers (𝕀 E) (𝕡 E) s sexticConjugateProduct = _
    simp only [sexticConjugateProduct]
    simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
        ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
        Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
        Int.cast_neg, sextic_real_pow_three, sextic_real_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
        dite_true, dite_false]
    constructor
    · exact ⟨⟨⟨⟨c₀.1, ⟨c₂.1, .inl ⟨2, by simp, by omega⟩⟩, by norm_num⟩, .inl ⟨2, by simp, by omega⟩⟩,
        c₀.1, ⟨c₂.1, .inl ⟨2, by simp, by omega⟩⟩, by norm_num⟩, .inl ⟨2, by simp, by omega⟩⟩
    · rw [c₀.2, c₂.2]; simp [g, u, s, sub_eq_add_neg]
  have evalI (x : ℝ) : evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) i.2 =
      E.fn "P" [x] * (E.fn "Q" [x])⁻¹ *
        ((𝕡 E).pow (f x) (ρ "p") * (𝕡 E).pow (g x) (ρ "p")) := by
    simp only [i, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors, List.head_cons]
    simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
        ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
        Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
        Int.cast_neg, sextic_real_pow_three, sextic_real_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
        dite_true, dite_false]
    simp only [K.pow_neg_one, (read₁ x).2, (read₂ x).2]
    rfl
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · intro h hi
    have eq : h = i := List.mem_singleton.1 hi
    subst h
    refine hF.mono fun x hx => ?_
    have hQ : (𝕡 E).powDefined (E.fn "Q6" [x]) (ρ "p") := hx.2.2.2.resolve_left (by simp)
    have hN := K.ne_zero _ _ hQ
    have hprod : f x * g x ≠ 0 := by
      rw [fact x]; exact mul_ne_zero (pow_ne_zero 2 ha) hN
    have hD (y : ℝ) (hy : y ≠ 0) : (𝕡 E).powDefined y (ρ "p") := by rw [hp]; exact K.int_defined y j hy
    change _ ∧ _
    refine ⟨hx.1, ⟨(read₁ x).1, trivial, .inr ?_⟩, (read₂ x).1, trivial, .inr ?_⟩
    · rw [(read₁ x).2]; exact hD _ (mul_ne_zero_iff.mp hprod).1
    · rw [(read₂ x).2]; exact hD _ (mul_ne_zero_iff.mp hprod).2
  · refine .of_forall fun x => ?_
    let s := assignmentWithIntegralValues ρ ["I1"] Φ "x" x
    have ep : s "p" = ρ "p" := by simp [s, assignmentWithIntegralValues]
    have hex : evalWithPowers (𝕀 E) (𝕡 E) s (.app2 .mul (.int (-2)) (.var "p")) = ((-2 * j : ℤ) : ℝ) := by
      simp [evalWithPowers, ep, hp]
    refine ⟨⟨(hc0 s).1, ⟨trivial, trivial⟩, .inr ?_⟩, trivial⟩
    change (𝕡 E).powDefined (evalWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 0))
      (evalWithPowers (𝕀 E) (𝕡 E) s (.app2 .mul (.int (-2)) (.var "p")))
    rw [(hc0 s).2, hex]
    exact K.int_defined a _ ha
  · have H := (hΦ i (by exact List.mem_cons_self ..)).const_mul ((𝕡 E).pow a (-2 * ρ "p"))
    rw [evalI t] at H
    have hd : (𝕡 E).pow a (-2 * ρ "p") *
        (E.fn "P" [t] * (E.fn "Q" [t])⁻¹ *
          ((𝕡 E).pow (f t) (ρ "p") * (𝕡 E).pow (g t) (ρ "p"))) =
        evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" t) (original).body := by
      have hid := congrArg (fun z => E.fn "P" [t] * (E.fn "Q" [t])⁻¹ * z)
        (sextic_real_factor_power_identity E ha hp (fact t))
      simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting]
      simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
          ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
          Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
          Int.cast_neg, sextic_real_pow_three, sextic_real_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
          dite_true, dite_false]
      have ext : (𝕀 E).ext = E := rfl
      simpa only [K.pow_neg_one, ext, mul_left_comm, mul_comm, mul_assoc] using hid
    rw [hd] at H
    convert H using 1 <;> try rfl
    funext x
    let s := assignmentWithIntegralValues ρ ["I1"] Φ "x" x
    change evalWithPowers (𝕀 E) (𝕡 E) s (Expr.app2 .mul
      (.pow (sexticCoeff 0) (.app2 .mul (.int (-2)) (.var "p"))) (.var "I1")) = _
    have ep : s "p" = ρ "p" := by simp [s, assignmentWithIntegralValues]
    have ei : s "I1" = Φ "I1" x := by simp [s, assignmentWithIntegralValues]
    simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
        ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
        Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
        Int.cast_neg, sextic_real_pow_three, sextic_real_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
        dite_true, dite_false]
    rw [(hc0 s).2, ep, ei]
    rfl

/-- `Q6 = (1 + x²)³ + x³`, `P = Q = 1`, `p = -1`, and `k = 1` give an
admissible instance with a quadratic and the product of its conjugate companions. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors_applies_real :
    ∃ E : HeadInterpretation ℝ,
      E.Admits HeadSemantics.real rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors.heads ∧
      ∃ ρ : String → ℝ,
        (∀ c ∈ (factorsRule).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
        ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (factorsRule).body := by
  let hs := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real hs
    (by simp [hs, AllHeadsHaveMeaning, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads,
      isPolynomial, polynomialCoefficient, polynomialDegree])
  have hP := hE isPolynomial (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  let S := sexticRealSampleHeads E false
  let ρ := sexticRealSampleEnv
  refine ⟨S, sextic_real_sample_admits E false hs hE, ρ, ?_, sextic_real_sample_body E false⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact sextic_real_sample_guards false hP hC hX c hc
  · have hf : IsPolynomialFunction (sexticRealFn S "Q6") :=
      ⟨sexticRealSamplePoly false, fun _ => ⟨trivial, by simp [S, sexticRealFn, sexticRealSampleHeads]⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have c0 : DefinedWithPowers (𝕀 S) (𝕡 S) ρ (sexticCoeff 0) ∧
          evalWithPowers (𝕀 S) (𝕡 S) ρ (sexticCoeff 0) = _ := sextic_real_coeff S hC hf 0 ρ
      refine ⟨c0.1, trivial, ?_⟩
      rw [c0.2, sextic_real_sample_q E false]
      norm_num [sexticRealSamplePoly, coeff_monomial, coeff_one, evalWithPowers]
    · rw [sextic_real_linear_coefficient_read S ρ hC hf, sextic_real_sample_q E false]
      norm_num [ρ, sexticRealSampleEnv, sexticRealSamplePoly, coeff_monomial, coeff_one]

end OSR.Rubi
