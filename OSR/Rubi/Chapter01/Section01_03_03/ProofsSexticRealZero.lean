module

public import OSR.Rubi.Chapter01.Section01_03_03.StatedSexticPower
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # The zero-constant sextic over ℝ and common coefficient lemmas -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Polynomial Filter Topology

local notation "𝕀" E => FieldInterpretation.real.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.realWithHeads E
local notation "zeroRule" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant
local notation "original" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting

def sexticRealFn (E : HeadInterpretation ℝ) (name : String) : PartialFunction ℝ :=
  ⟨fun v => E.fn name [v], fun v => E.fnDefined name [v]⟩

def sexticRealPolynomial (E : HeadInterpretation ℝ) : ℝ[X] :=
  polynomialOfFunction (sexticRealFn E "Q6").val

theorem sextic_real_coeff (E : HeadInterpretation ℝ)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (sexticRealFn E "Q6")) (n : ℕ) (ρ : String → ℝ) :
    DefinedWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff n) ∧
      evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff n) = (sexticRealPolynomial E).coeff n := by
  have h := coefficient_head_eq_polynomial_coeff hC hf n rfl
  simpa [sexticCoeff, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, DefinedSomewhere, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, FieldInterpretation.withHeadInterpretation,
    Function.update_self, sexticRealFn, sexticRealPolynomial, polynomialCoefficient] using
    And.intro (And.intro (show ∃ v, (sexticRealFn E "Q6").dom v from ⟨0, (hf.choose_spec 0).1⟩) h.1) h.2

theorem sextic_real_pow_two (E : HeadInterpretation ℝ) (z : ℝ) : (𝕡 E).pow z 2 = z ^ 2 :=
  (PowerDerivativeLaws.realWithHeads E).pow_two z

theorem sextic_real_pow_three (E : HeadInterpretation ℝ) (z : ℝ) : (𝕡 E).pow z 3 = z ^ 3 := by
  exact Real.rpow_natCast z 3

theorem sextic_real_positive_literal (E : HeadInterpretation ℝ) (ρ : String → ℝ)
    (a : Expr) (n : ℕ) (ha : DefinedWithPowers (𝕀 E) (𝕡 E) ρ a) :
    DefinedWithPowers (𝕀 E) (𝕡 E) ρ (.pow a (.int n)) := by
  exact ⟨ha, trivial, .inl ⟨rfl, n, (𝕀 E).toInt?_cast n, fun h => (not_lt_of_ge (Int.natCast_nonneg n) h).elim⟩⟩

theorem sextic_real_guards (E : HeadInterpretation ℝ) (ρ : String → ℝ)
    (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hc : ∀ c ∈ (original).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) :
    let q := sexticRealPolynomial E
    IsPolynomialFunction (sexticRealFn E "Q6") ∧ q.natDegree = 6 ∧
      q.coeff 1 = 0 ∧ q.coeff 5 = 0 ∧
      q.coeff 2 ^ 2 = 3 * q.coeff 0 * q.coeff 4 ∧
      q.coeff 2 ^ 3 = 27 * q.coeff 0 ^ 2 * q.coeff 6 := by
  have get (n : ℕ) (hn : n < (original).conditions.length) := hc (original).conditions[n] (List.getElem_mem hn)
  have hp := get 2 (by decide)
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.getElem_cons_succ, List.getElem_cons_zero] at hp
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
      Defined, DefinedArguments, eval, evalArguments, Function.update_self,
      Expr.args, Expr.closed, Bool.false_eq_true,
      Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
      Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three] at hp
  have hf : IsPolynomialFunction (sexticRealFn E "Q6") := (hP [sexticRealFn E "Q6"] []).1 hp.2
  have ex := get 3 (by decide)
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.getElem_cons_succ, List.getElem_cons_zero] at ex
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
      Defined, DefinedArguments, eval, evalArguments, Function.update_self,
      Expr.args, Expr.closed, Bool.false_eq_true,
      Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
      Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three] at ex
  have hd : (sexticRealPolynomial E).natDegree = 6 := natDegree_eq_of_exponent_head_eq hX 6 ex.2
  have h1 := get 5 (by decide)
  have h5 := get 6 (by decide)
  have h2 := get 7 (by decide)
  have h3 := get 8 (by decide)
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h5 h2 h3
  -- The conditions contain these exact coefficients, read by the same binder in each case.
  have co := fun n => (sextic_real_coeff E hC hf n ρ).2
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
      Defined, DefinedArguments, eval, evalArguments, Function.update_self,
      Expr.args, Expr.closed, Bool.false_eq_true,
      Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
      Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three] at h1 h5 h2 h3
  simp only [sexticCoeff] at co
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
      Defined, DefinedArguments, eval, evalArguments, Function.update_self,
      Expr.args, Expr.closed, Bool.false_eq_true,
      Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
      Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three] at co
  have c0 := co 0
  have c1 := co 1
  have c2 := co 2
  have c4 := co 4
  have c5 := co 5
  have c6 := co 6
  push_cast at c0 c1 c2 c4 c5 c6
  refine ⟨hf, hd, ?_, ?_, ?_, ?_⟩
  · simpa only [c1] using h1.2
  · simpa only [c5] using h5.2
  · have H := h2.2
    rw [c0, c2, c4] at H
    linear_combination H
  · have H := h3.2
    rw [c0, c2, c6] at H
    linear_combination H

private theorem sextic_real_zero_factor (E : HeadInterpretation ℝ) (ρ : String → ℝ)
    (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hc : ∀ c ∈ (original).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c)
    (hz : ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ
      (.eq (sexticCoeff 0) (.int 0))) (x : ℝ) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) sexticZeroFactor ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) sexticZeroFactor = E.fn "Q6" [x] := by
  obtain ⟨hf, hd, h1, h5, h2, h3⟩ := sextic_real_guards E ρ hP hC hX hc
  have ev := eval_coefficients hf (n := 7) (by change (sexticRealPolynomial E).natDegree < 7; omega) x
  change E.fn "Q6" [x] = ∑ i ∈ Finset.range 7, (sexticRealPolynomial E).coeff i * x ^ i at ev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    h1, h5, zero_mul, add_zero] at ev
  have co (n : ℕ) := sextic_real_coeff E hC hf n (Function.update ρ "x" x)
  have cz : evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) = _ := (sextic_real_coeff E hC hf 0 ρ).2
  have ha : (sexticRealPolynomial E).coeff 0 = 0 := by
    have H : evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) = 0 := by simpa only [evalWithPowers, Int.cast_zero] using hz.2.2
    rwa [cz] at H
  have hb : (sexticRealPolynomial E).coeff 2 = 0 := by
    rw [ha, mul_zero, zero_mul] at h2
    exact by_contra fun h => pow_ne_zero 2 h h2
  have d := co 3; have e := co 4; have f := co 6
  change DefinedWithPowers _ _ _ (sexticCoeff 3) ∧
    evalWithPowers _ _ _ (sexticCoeff 3) = _ at d
  change DefinedWithPowers _ _ _ (sexticCoeff 4) ∧
    evalWithPowers _ _ _ (sexticCoeff 4) = _ at e
  change DefinedWithPowers _ _ _ (sexticCoeff 6) ∧
    evalWithPowers _ _ _ (sexticCoeff 6) = _ at f
  simp only [sexticZeroFactor]
  constructor
  · exact ⟨sextic_real_positive_literal E _ _ 3 trivial, ⟨d.1, e.1, trivial⟩,
      f.1, sextic_real_positive_literal E _ _ 3 trivial⟩
  · simp only [evalWithPowers, Function.update_self, Int.cast_ofNat, sextic_real_pow_three,
      d.2, e.2, f.2, ev, ha, hb]
    ring


/-- Factoring out `x³` preserves the source integrand without a new point exclusion. -/
theorem sextic_zero_holds_real_core :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads zeroRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads, isPolynomial, polynomialCoefficient, polynomialDegree], ?_⟩
  intro E hE
  have hP := hE isPolynomial (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  change ReductionHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (zeroRule).conditions
    (original).body (.var "I1") (zeroRule).integrals
  intro ρ hc t hF
  have hn := sextic_real_zero_factor E ρ hP hC hX
    (fun c h => hc c (List.mem_append_left _ h)) (hc _ (List.mem_append_right _ (by simp)))
  let i := ((zeroRule).integrals.head (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant]))
  have hv (x : ℝ) : evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) i.2 =
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (original).body := by
    simp only [i, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting,
      List.head_cons, evalWithPowers, evalArgumentsWithPowers, Expr.args, Function.update_self, (hn x).2]
    rfl
  refine ⟨?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · intro j hj
    have hj' : j = i := List.mem_singleton.1 hj
    subst j
    refine hF.mono fun x h => ?_
    change _ ∧ _ at h ⊢
    refine ⟨h.1, (hn x).1, ?_⟩
    have H := h.2.2.2
    simp only [Expr.closed, Bool.false_eq_true, false_and, false_or] at H ⊢
    exact ⟨trivial, by rwa [(hn x).2]⟩
  · have H := hΦ i (by exact List.mem_cons_self ..)
    rw [hv t] at H
    simpa [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant, assignmentWithIntegralValues, evalWithPowers, Function.update_of_ne, i] using H

def sexticRealSamplePoly (zero : Bool) : ℝ[X] :=
  (if zero then monomial 3 1 else monomial 0 1 + monomial 2 3 + monomial 3 1 + monomial 4 3) + monomial 6 1

def sexticRealSampleHeads (E : HeadInterpretation ℝ) (zero : Bool) : HeadInterpretation ℝ :=
  { E with fn := fun name xs => if name = "Q6" then (sexticRealSamplePoly zero).eval (xs.headD 0) else 1
           fnDefined := fun _ _ => True }

theorem sextic_real_sample_admits (E : HeadInterpretation ℝ) (zero : Bool) (hs : List HeadSemantics)
    (hE : E.Admits HeadSemantics.real hs) : (sexticRealSampleHeads E zero).Admits HeadSemantics.real hs := by
  intro h hm m he
  cases m <;> exact hE h hm _ he

def sexticRealSampleEnv (n : String) : ℝ := if n = "k" then 1 else -1

theorem sextic_real_sample_q (E : HeadInterpretation ℝ) (zero : Bool) :
    sexticRealPolynomial (sexticRealSampleHeads E zero) = sexticRealSamplePoly zero :=
  polynomialOfFunction_eq fun _ => by simp [sexticRealFn, sexticRealSampleHeads]

private theorem sextic_real_sample_degree (zero : Bool) : (sexticRealSamplePoly zero).natDegree = 6 := by
  cases zero
  · have h2 : ((1 : ℝ[X]) + monomial 2 3).natDegree = 2 := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by norm_num [natDegree_monomial])]
      norm_num [natDegree_monomial]
    have h3 : ((1 : ℝ[X]) + monomial 2 3 + monomial 3 1).natDegree = 3 := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by norm_num [h2, natDegree_monomial])]
      norm_num [natDegree_monomial]
    have h4 : ((1 : ℝ[X]) + monomial 2 3 + monomial 3 1 + monomial 4 3).natDegree = 4 := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by norm_num [h3, natDegree_monomial])]
      norm_num [natDegree_monomial]
    change ((1 : ℝ[X]) + monomial 2 3 + monomial 3 1 + monomial 4 3 + monomial 6 1).natDegree = _
    rw [natDegree_add_eq_right_of_natDegree_lt (by norm_num [h4, natDegree_monomial])]
    norm_num [natDegree_monomial]
  · simp [sexticRealSamplePoly, natDegree_add_eq_right_of_natDegree_lt, natDegree_monomial]

theorem sextic_real_sample_guards {E : HeadInterpretation ℝ} (zero : Bool)
    (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) :
    ∀ c ∈ (original).conditions, ConditionHoldsWithPowers (𝕀 (sexticRealSampleHeads E zero))
      (𝕡 (sexticRealSampleHeads E zero)) sexticRealSampleEnv c := by
  let S := sexticRealSampleHeads E zero
  have hf : IsPolynomialFunction (sexticRealFn S "Q6") := ⟨sexticRealSamplePoly zero, fun _ => ⟨trivial, by simp [S, sexticRealFn, sexticRealSampleHeads]⟩⟩
  have con (name : String) (hne : name ≠ "Q6") : IsPolynomialFunction (sexticRealFn S name) :=
    ⟨1, fun _ => ⟨trivial, by simp [S, sexticRealFn, sexticRealSampleHeads, hne]⟩⟩
  have co (n : ℕ) := sextic_real_coeff S hC hf n sexticRealSampleEnv
  have d (n : ℕ) := (co n).1
  have e (n : ℕ) := (co n).2
  have H : S.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning := hX
  have hx : S.bindDefined polynomialDegree.sym [sexticRealFn S "Q6"] [] :=
    (H.2 _ _).2 ⟨hf, fun h => by have hh := sextic_real_sample_degree zero; rw [← sextic_real_sample_q E zero, ← show polynomialOfFunction (sexticRealFn S "Q6").val = sexticRealPolynomial S from rfl, h, natDegree_zero] at hh; omega⟩
  have hdeg := exponent_head_eq_natDegree H (sexticRealFn S "Q6")
  change _ = ((sexticRealPolynomial S).natDegree : ℝ) at hdeg
  rw [sextic_real_sample_q E zero, sextic_real_sample_degree] at hdeg
  have pred (name : String) (hn : IsPolynomialFunction (sexticRealFn S name)) : S.pred isPolynomial.sym [sexticRealFn S name] [] :=
    (hP [sexticRealFn S name] []).2 hn
  intro c hc
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨trivial, -1, by simp [evalWithPowers, sexticRealSampleEnv]⟩
  · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, sexticRealSampleEnv,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
        Defined, DefinedArguments, eval, evalArguments, Function.update_self,
        Expr.args, Expr.closed, Bool.false_eq_true,
        Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
        Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three]
    exact ⟨⟨0, trivial⟩, pred "Q6" hf⟩
  · simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
        Defined, DefinedArguments, eval, evalArguments, Function.update_self,
        Expr.args, Expr.closed, Bool.false_eq_true,
        Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
        Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three]
    refine ⟨⟨⟨0, trivial⟩, hx⟩, ?_⟩
    simpa only [Nat.cast_ofNat, polynomialDegree, sexticRealFn, S, FieldInterpretation.withHeadInterpretation] using hdeg
  · refine ⟨d 6, trivial, ?_⟩
    have he : evalWithPowers (𝕀 S) (𝕡 S) sexticRealSampleEnv (sexticCoeff 6) = _ := e 6
    change evalWithPowers (𝕀 S) (𝕡 S) sexticRealSampleEnv (sexticCoeff 6) ≠ _
    rw [he, sextic_real_sample_q E zero]
    cases zero <;> norm_num [sexticRealSamplePoly, coeff_monomial, coeff_one, coeff_C, evalWithPowers]
  · refine ⟨d 1, trivial, ?_⟩
    have he : evalWithPowers (𝕀 S) (𝕡 S) sexticRealSampleEnv (sexticCoeff 1) = _ := e 1
    change evalWithPowers (𝕀 S) (𝕡 S) sexticRealSampleEnv (sexticCoeff 1) = _
    rw [he, sextic_real_sample_q E zero]
    cases zero <;> norm_num [sexticRealSamplePoly, coeff_monomial, coeff_one, coeff_C, evalWithPowers]
  · refine ⟨d 5, trivial, ?_⟩
    have he : evalWithPowers (𝕀 S) (𝕡 S) sexticRealSampleEnv (sexticCoeff 5) = _ := e 5
    change evalWithPowers (𝕀 S) (𝕡 S) sexticRealSampleEnv (sexticCoeff 5) = _
    rw [he, sextic_real_sample_q E zero]
    cases zero <;> norm_num [sexticRealSamplePoly, coeff_monomial, coeff_one, coeff_C, evalWithPowers]
  · refine ⟨⟨sextic_real_positive_literal S _ _ 2 (d 2), ⟨⟨trivial, trivial⟩, d 0⟩, d 4⟩, trivial, ?_⟩
    have he (n : ℕ) := e n
    simp only [sexticCoeff] at he
    simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
        Defined, DefinedArguments, eval, evalArguments, Function.update_self,
        Expr.args, Expr.closed, Bool.false_eq_true,
        Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
        Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three] at he ⊢
    have h0 := he 0; have h2 := he 2; have h4 := he 4
    push_cast at h0 h2 h4
    rw [h0, h2, h4, sextic_real_sample_q E zero]
    cases zero <;> norm_num [sexticRealSamplePoly, coeff_monomial, coeff_one, coeff_C]
  · refine ⟨⟨sextic_real_positive_literal S _ _ 3 (d 2), ⟨⟨trivial, trivial⟩, sextic_real_positive_literal S _ _ 2 (d 0)⟩, d 6⟩, trivial, ?_⟩
    have he (n : ℕ) := e n
    simp only [sexticCoeff] at he
    simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
        Defined, DefinedArguments, eval, evalArguments, Function.update_self,
        Expr.args, Expr.closed, Bool.false_eq_true,
        Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
        Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three] at he ⊢
    have h0 := he 0; have h2 := he 2; have h6 := he 6
    push_cast at h0 h2 h6
    rw [h0, h2, h6, sextic_real_sample_q E zero]
    cases zero <;> norm_num [sexticRealSamplePoly, coeff_monomial, coeff_one, coeff_C]
  · simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
        Defined, DefinedArguments, eval, evalArguments, Function.update_self,
        Expr.args, Expr.closed, Bool.false_eq_true,
        Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
        Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three]
    exact ⟨⟨0, trivial⟩, pred "P" (con "P" (by decide))⟩
  · simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
        Defined, DefinedArguments, eval, evalArguments, Function.update_self,
        Expr.args, Expr.closed, Bool.false_eq_true,
        Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
        Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three]
    exact ⟨⟨0, trivial⟩, pred "Q" (con "Q" (by decide))⟩

theorem sextic_real_sample_body (E : HeadInterpretation ℝ) (zero : Bool) :
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers (𝕀 (sexticRealSampleHeads E zero)) (𝕡 (sexticRealSampleHeads E zero))
      (Function.update sexticRealSampleEnv "x" x) (original).body := by
  have hn : (sexticRealSamplePoly zero).eval 1 ≠ 0 := by
    cases zero <;> norm_num [sexticRealSamplePoly, eval_monomial]
  have hcont : Continuous fun x : ℝ => (sexticRealSamplePoly zero).eval x := by
    cases zero <;> simp only [sexticRealSamplePoly, ite_true, Bool.false_eq_true, ite_false, eval_add, eval_monomial] <;> fun_prop
  have h := hcont.continuousAt.eventually_ne hn
  refine h.mono fun x hx => ?_
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting]
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
      Defined, DefinedArguments, eval, evalArguments, Function.update_self,
      Expr.args, Expr.closed, Bool.false_eq_true,
      Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
      Int.cast_neg, Int.cast_one, sextic_real_pow_two, sextic_real_pow_three]
  simp only [sexticRealSampleEnv, Function.update_of_ne (show "p" ≠ "x" by decide),
    FieldInterpretation.withHeadInterpretation, sexticRealSampleHeads, ite_eq_left rfl,
    ite_eq_right (show "Q" ≠ "Q6" by decide), List.headD_cons, true_and]
  exact ⟨.inl ⟨-1, by simp, fun _ => one_ne_zero⟩, .inr ⟨hx, -1, by simp⟩⟩

theorem sextic_zero_applies_real_core :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads ∧
      ∃ ρ : String → ℝ,
        (∀ c ∈ (zeroRule).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
        ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x)
          (zeroRule).body := by
  let zero := true
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads
    (by simp [AllHeadsHaveMeaning, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads, isPolynomial, polynomialCoefficient, polynomialDegree])
  have hP := hE isPolynomial (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads]) _ rfl
  let S := sexticRealSampleHeads E zero
  refine ⟨S, sextic_real_sample_admits E zero _ hE, sexticRealSampleEnv, ?_, sextic_real_sample_body E zero⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact sextic_real_sample_guards zero hP hC hX c hc
  · obtain rfl := List.mem_singleton.1 hc
    have hf : IsPolynomialFunction (sexticRealFn S "Q6") :=
      ⟨sexticRealSamplePoly zero, fun _ => ⟨trivial, by simp [S, sexticRealFn, sexticRealSampleHeads]⟩⟩
    obtain ⟨hd, he⟩ := sextic_real_coeff S hC hf 0 sexticRealSampleEnv
    change evalWithPowers _ _ _ (sexticCoeff 0) = _ at he
    rw [sextic_real_sample_q E zero] at he
    exact ⟨hd, trivial, by simp [he, evalWithPowers, sexticRealSamplePoly, coeff_monomial, zero]⟩

end OSR.Rubi
