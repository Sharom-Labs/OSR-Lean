module

public import OSR.Rubi.Chapter01.Section01_03_03.StatedSexticPower
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # Factoring a constrained sextic without introducing a radical -/

namespace OSR.Rubi

open Lean.Parser.Tactic
open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Polynomial Filter Topology

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E
local notation "original" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting

private def sexticFn (E : HeadInterpretation ℂ) (name : String) : PartialFunction ℂ :=
  ⟨fun v => E.fn name [v], fun v => E.fnDefined name [v]⟩

private def sexticPolynomial (E : HeadInterpretation ℂ) : ℂ[X] :=
  polynomialOfFunction (sexticFn E "Q6").val

private theorem sextic_coeff (E : HeadInterpretation ℂ)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (sexticFn E "Q6")) (n : ℕ) (ρ : String → ℂ) :
    DefinedWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff n) ∧
      evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff n) = (sexticPolynomial E).coeff n := by
  have h := coefficient_head_eq_polynomial_coeff hC hf n rfl
  simpa [sexticCoeff, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, DefinedSomewhere, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, FieldInterpretation.withHeadInterpretation,
    Function.update_self, sexticFn, sexticPolynomial, polynomialCoefficient] using
    And.intro (And.intro (show ∃ v, (sexticFn E "Q6").dom v from ⟨0, (hf.choose_spec 0).1⟩) h.1) h.2

private theorem sextic_pow_two (E : HeadInterpretation ℂ) (z : ℂ) : (𝕡 E).pow z 2 = z ^ 2 :=
  (PowerDerivativeLaws.complexWithHeads E).pow_two z

private theorem sextic_pow_three (E : HeadInterpretation ℂ) (z : ℂ) : (𝕡 E).pow z 3 = z ^ 3 := by
  change z ^ (3 : ℂ) = z ^ (3 : ℕ)
  norm_cast

private theorem sextic_positive_literal (E : HeadInterpretation ℂ) (ρ : String → ℂ)
    (a : Expr) (n : ℕ) (ha : DefinedWithPowers (𝕀 E) (𝕡 E) ρ a) :
    DefinedWithPowers (𝕀 E) (𝕡 E) ρ (.pow a (.int n)) := by
  exact ⟨ha, trivial, .inl ⟨rfl, n, (𝕀 E).toInt?_cast n, fun h => (not_lt_of_ge (Int.natCast_nonneg n) h).elim⟩⟩

local macro "read_sextic" loc:(location)? : tactic =>
  `(tactic| simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers,
    evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodiesAsFunctions, evalBodies,
    Defined, DefinedArguments, eval, evalArguments, Function.update_self,
    Expr.args, Expr.closed, Bool.false_eq_true,
    Bool.true_eq, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero,
    Int.cast_neg, Int.cast_one, sextic_pow_two, sextic_pow_three] $[$loc]?)

private theorem sextic_guards (E : HeadInterpretation ℂ) (ρ : String → ℂ)
    (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hc : ∀ c ∈ (original).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) :
    let q := sexticPolynomial E
    IsPolynomialFunction (sexticFn E "Q6") ∧ q.natDegree = 6 ∧
      q.coeff 1 = 0 ∧ q.coeff 5 = 0 ∧
      q.coeff 2 ^ 2 = 3 * q.coeff 0 * q.coeff 4 ∧
      q.coeff 2 ^ 3 = 27 * q.coeff 0 ^ 2 * q.coeff 6 := by
  have get (n : ℕ) (hn : n < (original).conditions.length) := hc (original).conditions[n] (List.getElem_mem hn)
  have hp := get 2 (by decide)
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.getElem_cons_succ, List.getElem_cons_zero] at hp
  read_sextic at hp
  have hf : IsPolynomialFunction (sexticFn E "Q6") := (hP [sexticFn E "Q6"] []).1 hp.2
  have ex := get 3 (by decide)
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.getElem_cons_succ, List.getElem_cons_zero] at ex
  read_sextic at ex
  have hd : (sexticPolynomial E).natDegree = 6 := natDegree_eq_of_exponent_head_eq hX 6 ex.2
  have h1 := get 5 (by decide)
  have h5 := get 6 (by decide)
  have h2 := get 7 (by decide)
  have h3 := get 8 (by decide)
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h5 h2 h3
  -- The conditions contain these exact coefficients, read by the same binder in each case.
  have co := fun n => (sextic_coeff E hC hf n ρ).2
  read_sextic at h1 h5 h2 h3
  simp only [sexticCoeff] at co
  read_sextic at co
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

private theorem sextic_normalized (E : HeadInterpretation ℂ) (ρ : String → ℂ) (zero : Bool)
    (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hc : ∀ c ∈ (original).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c)
    (hz : ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ
      (if zero then .eq (sexticCoeff 0) (.int 0) else .ne (sexticCoeff 0) (.int 0))) (x : ℂ) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticNormalized zero) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticNormalized zero) = E.fn "Q6" [x] := by
  obtain ⟨hf, hd, h1, h5, h2, h3⟩ := sextic_guards E ρ hP hC hX hc
  have ev := eval_coefficients hf (n := 7) (by change (sexticPolynomial E).natDegree < 7; omega) x
  change E.fn "Q6" [x] = ∑ i ∈ Finset.range 7, (sexticPolynomial E).coeff i * x ^ i at ev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    h1, h5, zero_mul, add_zero] at ev
  have co (n : ℕ) := sextic_coeff E hC hf n (Function.update ρ "x" x)
  have cz : evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) = _ := (sextic_coeff E hC hf 0 ρ).2
  cases zero
  · have ha : (sexticPolynomial E).coeff 0 ≠ 0 := by
      have H : evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) ≠ 0 := by simpa only [evalWithPowers, Int.cast_zero] using hz.2.2
      rwa [cz] at H
    have a := co 0; have b := co 2; have d := co 3
    change DefinedWithPowers _ _ _ (sexticCoeff 0) ∧
      evalWithPowers _ _ _ (sexticCoeff 0) = _ at a
    change DefinedWithPowers _ _ _ (sexticCoeff 2) ∧
      evalWithPowers _ _ _ (sexticCoeff 2) = _ at b
    change DefinedWithPowers _ _ _ (sexticCoeff 3) ∧
      evalWithPowers _ _ _ (sexticCoeff 3) = _ at d
    simp only [sexticNormalized, Bool.false_eq_true, ite_false]
    constructor
    · refine ⟨⟨sextic_positive_literal E _ _ 3 ⟨a.1, (show DefinedWithPowers (𝕀 E) (𝕡 E) _ (.app2 .div _ (.int 3)) from ⟨⟨b.1, sextic_positive_literal E _ _ 2 trivial⟩, trivial, by norm_num [evalWithPowers]⟩)⟩,
        sextic_positive_literal E _ _ 2 a.1, ?_⟩, d.1, sextic_positive_literal E _ _ 3 trivial⟩
      simp only [evalWithPowers, Int.cast_ofNat, sextic_pow_two, a.2]
      exact pow_ne_zero 2 ha
    · simp only [evalWithPowers, Function.update_self, sextic_pow_two, sextic_pow_three,
        a.2, b.2, d.2, Int.cast_ofNat]
      rw [ev]
      field_simp [ha]
      linear_combination 9 * (sexticPolynomial E).coeff 0 * x ^ 4 * h2 + x ^ 6 * h3
  · have ha : (sexticPolynomial E).coeff 0 = 0 := by
      have H : evalWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) = 0 := by simpa only [evalWithPowers, Int.cast_zero] using hz.2.2
      rwa [cz] at H
    have hb : (sexticPolynomial E).coeff 2 = 0 := by
      rw [ha, mul_zero, zero_mul] at h2
      exact by_contra fun h => pow_ne_zero 2 h h2
    have d := co 3; have e := co 4; have f := co 6
    change DefinedWithPowers _ _ _ (sexticCoeff 3) ∧
      evalWithPowers _ _ _ (sexticCoeff 3) = _ at d
    change DefinedWithPowers _ _ _ (sexticCoeff 4) ∧
      evalWithPowers _ _ _ (sexticCoeff 4) = _ at e
    change DefinedWithPowers _ _ _ (sexticCoeff 6) ∧
      evalWithPowers _ _ _ (sexticCoeff 6) = _ at f
    simp only [sexticNormalized, ite_true]
    constructor
    · exact ⟨sextic_positive_literal E _ _ 3 trivial, ⟨d.1, e.1, trivial⟩,
        f.1, sextic_positive_literal E _ _ 3 trivial⟩
    · simp only [evalWithPowers, Function.update_self, Int.cast_ofNat, sextic_pow_three,
        d.2, e.2, f.2, ev, ha, hb]
      ring

private theorem sextic_variant (zero : Bool) (suffix : String) :
    CalculusRule.HoldsForAllExponentsWithHeads sexticPowerHeads (sexticPowerVariant zero suffix) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, sexticPowerHeads, isPolynomial, polynomialCoefficient, polynomialDegree], ?_⟩
  intro E hE
  have hP := hE isPolynomial (by simp [sexticPowerHeads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [sexticPowerHeads]) _ rfl
  have hX := hE polynomialDegree (by simp [sexticPowerHeads]) _ rfl
  change ReductionHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (sexticPowerVariant zero suffix).conditions
    (original).body (.var "I1") (sexticPowerVariant zero suffix).integrals
  intro ρ hc t hF
  have hn := sextic_normalized E ρ zero hP hC hX
    (fun c h => hc c (List.mem_append_left _ h)) (hc _ (List.mem_append_right _ (by simp)))
  let i := ((sexticPowerVariant zero suffix).integrals.head (by simp [sexticPowerVariant]))
  have hv (x : ℂ) : evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) i.2 =
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (original).body := by
    simp only [i, sexticPowerVariant, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting,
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
    simpa [sexticPowerVariant, assignmentWithIntegralValues, evalWithPowers, Function.update_of_ne, i] using H

/-- The normalized quadratic cube agrees with the source sextic at every point. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube.heads
      rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube .complex :=
  sextic_variant false _

/-- Factoring out `x³` preserves the source integrand without a new point exclusion. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads
      rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant .complex :=
  sextic_variant true _

private def sexticSamplePoly (zero : Bool) : ℂ[X] :=
  (if zero then monomial 3 1 else monomial 0 1 + monomial 2 3 + monomial 4 3) + monomial 6 1

private def sexticSampleHeads (E : HeadInterpretation ℂ) (zero : Bool) : HeadInterpretation ℂ :=
  { E with fn := fun name xs => if name = "Q6" then (sexticSamplePoly zero).eval (xs.headD 0) else 1
           fnDefined := fun _ _ => True }

private theorem sextic_sample_admits (E : HeadInterpretation ℂ) (zero : Bool) (hs : List HeadSemantics)
    (hE : E.Admits HeadSemantics.complex hs) : (sexticSampleHeads E zero).Admits HeadSemantics.complex hs := by
  intro h hm m he
  cases m <;> exact hE h hm _ he

private def sexticSampleEnv (_ : String) : ℂ := -1

private theorem sextic_sample_q (E : HeadInterpretation ℂ) (zero : Bool) :
    sexticPolynomial (sexticSampleHeads E zero) = sexticSamplePoly zero :=
  polynomialOfFunction_eq fun _ => by simp [sexticFn, sexticSampleHeads]

private theorem sextic_sample_degree (zero : Bool) : (sexticSamplePoly zero).natDegree = 6 := by
  cases zero <;> simp [sexticSamplePoly, natDegree_add_eq_right_of_natDegree_lt,
    natDegree_monomial]

private theorem sextic_sample_guards {E : HeadInterpretation ℂ} (zero : Bool)
    (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) :
    ∀ c ∈ (original).conditions, ConditionHoldsWithPowers (𝕀 (sexticSampleHeads E zero))
      (𝕡 (sexticSampleHeads E zero)) sexticSampleEnv c := by
  let S := sexticSampleHeads E zero
  have hf : IsPolynomialFunction (sexticFn S "Q6") := ⟨sexticSamplePoly zero, fun _ => ⟨trivial, by simp [S, sexticFn, sexticSampleHeads]⟩⟩
  have con (name : String) (hne : name ≠ "Q6") : IsPolynomialFunction (sexticFn S name) :=
    ⟨1, fun _ => ⟨trivial, by simp [S, sexticFn, sexticSampleHeads, hne]⟩⟩
  have co (n : ℕ) := sextic_coeff S hC hf n sexticSampleEnv
  have d (n : ℕ) := (co n).1
  have e (n : ℕ) := (co n).2
  have H : S.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning := hX
  have hx : S.bindDefined polynomialDegree.sym [sexticFn S "Q6"] [] :=
    (H.2 _ _).2 ⟨hf, fun h => by have hh := sextic_sample_degree zero; rw [← sextic_sample_q E zero, ← show polynomialOfFunction (sexticFn S "Q6").val = sexticPolynomial S from rfl, h, natDegree_zero] at hh; omega⟩
  have hdeg := exponent_head_eq_natDegree H (sexticFn S "Q6")
  change _ = ((sexticPolynomial S).natDegree : ℂ) at hdeg
  rw [sextic_sample_q E zero, sextic_sample_degree] at hdeg
  have pred (name : String) (hn : IsPolynomialFunction (sexticFn S name)) : S.pred isPolynomial.sym [sexticFn S name] [] :=
    (hP [sexticFn S name] []).2 hn
  intro c hc
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨trivial, -1, by simp [evalWithPowers, sexticSampleEnv]⟩
  · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, sexticSampleEnv,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · read_sextic
    exact ⟨⟨0, trivial⟩, pred "Q6" hf⟩
  · read_sextic
    refine ⟨⟨⟨0, trivial⟩, hx⟩, ?_⟩
    simpa only [Nat.cast_ofNat, polynomialDegree, sexticFn, S, FieldInterpretation.withHeadInterpretation] using hdeg
  · refine ⟨d 6, trivial, ?_⟩
    have he : evalWithPowers (𝕀 S) (𝕡 S) sexticSampleEnv (sexticCoeff 6) = _ := e 6
    change evalWithPowers (𝕀 S) (𝕡 S) sexticSampleEnv (sexticCoeff 6) ≠ _
    rw [he, sextic_sample_q E zero]
    cases zero <;> norm_num [sexticSamplePoly, coeff_monomial, coeff_one, coeff_C, evalWithPowers]
  · refine ⟨d 1, trivial, ?_⟩
    have he : evalWithPowers (𝕀 S) (𝕡 S) sexticSampleEnv (sexticCoeff 1) = _ := e 1
    change evalWithPowers (𝕀 S) (𝕡 S) sexticSampleEnv (sexticCoeff 1) = _
    rw [he, sextic_sample_q E zero]
    cases zero <;> norm_num [sexticSamplePoly, coeff_monomial, coeff_one, coeff_C, evalWithPowers]
  · refine ⟨d 5, trivial, ?_⟩
    have he : evalWithPowers (𝕀 S) (𝕡 S) sexticSampleEnv (sexticCoeff 5) = _ := e 5
    change evalWithPowers (𝕀 S) (𝕡 S) sexticSampleEnv (sexticCoeff 5) = _
    rw [he, sextic_sample_q E zero]
    cases zero <;> norm_num [sexticSamplePoly, coeff_monomial, coeff_one, coeff_C, evalWithPowers]
  · refine ⟨⟨sextic_positive_literal S _ _ 2 (d 2), ⟨⟨trivial, trivial⟩, d 0⟩, d 4⟩, trivial, ?_⟩
    have he (n : ℕ) := e n
    simp only [sexticCoeff] at he
    read_sextic at he ⊢
    have h0 := he 0; have h2 := he 2; have h4 := he 4
    push_cast at h0 h2 h4
    rw [h0, h2, h4, sextic_sample_q E zero]
    cases zero <;> norm_num [sexticSamplePoly, coeff_monomial, coeff_one, coeff_C]
  · refine ⟨⟨sextic_positive_literal S _ _ 3 (d 2), ⟨⟨trivial, trivial⟩, sextic_positive_literal S _ _ 2 (d 0)⟩, d 6⟩, trivial, ?_⟩
    have he (n : ℕ) := e n
    simp only [sexticCoeff] at he
    read_sextic at he ⊢
    have h0 := he 0; have h2 := he 2; have h6 := he 6
    push_cast at h0 h2 h6
    rw [h0, h2, h6, sextic_sample_q E zero]
    cases zero <;> norm_num [sexticSamplePoly, coeff_monomial, coeff_one, coeff_C]
  · read_sextic
    exact ⟨⟨0, trivial⟩, pred "P" (con "P" (by decide))⟩
  · read_sextic
    exact ⟨⟨0, trivial⟩, pred "Q" (con "Q" (by decide))⟩

private theorem sextic_sample_body (E : HeadInterpretation ℂ) (zero : Bool) :
    ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers (𝕀 (sexticSampleHeads E zero)) (𝕡 (sexticSampleHeads E zero))
      (Function.update sexticSampleEnv "x" x) (original).body := by
  have hn : (sexticSamplePoly zero).eval 1 ≠ 0 := by
    cases zero <;> norm_num [sexticSamplePoly, eval_monomial]
  have hcont : Continuous fun x : ℂ => (sexticSamplePoly zero).eval x := by
    cases zero <;> simp only [sexticSamplePoly, ite_true, Bool.false_eq_true, ite_false, eval_add, eval_monomial] <;> fun_prop
  have h := hcont.continuousAt.eventually_ne hn
  refine h.mono fun x hx => ?_
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting]
  read_sextic
  simp only [sexticSampleEnv, Function.update_of_ne (show "p" ≠ "x" by decide),
    FieldInterpretation.withHeadInterpretation, sexticSampleHeads, ite_eq_left rfl,
    ite_eq_right (show "Q" ≠ "Q6" by decide), List.headD_cons, true_and]
  exact ⟨.inl ⟨-1, by simp, fun _ => one_ne_zero⟩, .inr ⟨hx, -1, by simp⟩⟩

/-- At `P = Q = 1`, `p = -1`, and `Q6 = x³ + x⁶`, the source is defined near
`x = 1`, but the printed constant uses a negative power of the zero constant coefficient. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads original .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let S := sexticSampleHeads E true
  let ρ := sexticSampleEnv
  have hP := hE isPolynomial (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  apply not_reductionHoldsForAllExponents_of_result_not_defined ρ 1
    (sextic_sample_guards true hP hC hX) (sextic_sample_body E true) _
    (h.2 S (sextic_sample_admits E true _ hE))
  intro Φ bad
  have hf : IsPolynomialFunction (sexticFn S "Q6") :=
    ⟨sexticSamplePoly true, fun _ => ⟨trivial, by simp [S, sexticFn, sexticSampleHeads]⟩⟩
  have hc := (sextic_coeff S hC hf 0 (assignmentWithIntegralValues ρ ["I1"] Φ "x" 1)).2
  rw [sextic_sample_q E true] at hc
  simp only [sexticCoeff, sexticSamplePoly, ite_true, coeff_add, coeff_monomial] at hc
  norm_num at hc
  simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting, DefinedWithPowers,
    Expr.closed, Bool.false_eq_true, Bool.and_false, false_and, false_or] at bad
  have H := bad.1.2.1.2.2.2
  rw [hc] at H
  rcases H with H | H
  · simp [Complex.mem_slitPlane_iff] at H
  · exact H.1 rfl

private theorem sextic_variant_applies (zero : Bool) (suffix : String) :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex sexticPowerHeads ∧
      ∃ ρ : String → ℂ,
        (∀ c ∈ (sexticPowerVariant zero suffix).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
        ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x)
          (sexticPowerVariant zero suffix).body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex sexticPowerHeads
    (by simp [AllHeadsHaveMeaning, sexticPowerHeads, isPolynomial, polynomialCoefficient, polynomialDegree])
  have hP := hE isPolynomial (by simp [sexticPowerHeads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [sexticPowerHeads]) _ rfl
  have hX := hE polynomialDegree (by simp [sexticPowerHeads]) _ rfl
  let S := sexticSampleHeads E zero
  refine ⟨S, sextic_sample_admits E zero _ hE, sexticSampleEnv, ?_, sextic_sample_body E zero⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact sextic_sample_guards zero hP hC hX c hc
  · obtain rfl := List.mem_singleton.1 hc
    have hf : IsPolynomialFunction (sexticFn S "Q6") :=
      ⟨sexticSamplePoly zero, fun _ => ⟨trivial, by simp [S, sexticFn, sexticSampleHeads]⟩⟩
    obtain ⟨hd, he⟩ := sextic_coeff S hC hf 0 sexticSampleEnv
    change evalWithPowers _ _ _ (sexticCoeff 0) = _ at he
    rw [sextic_sample_q E zero] at he
    cases zero <;> refine ⟨hd, trivial, ?_⟩ <;>
      simp [he, evalWithPowers, sexticSamplePoly, coeff_monomial, coeff_one]

theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube_applies_complex :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex sexticPowerHeads ∧
      ∃ ρ : String → ℂ,
        (∀ c ∈ rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube.conditions,
          ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
        ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x)
          rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube.body :=
  sextic_variant_applies false _

theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant_applies_complex :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex sexticPowerHeads ∧
      ∃ ρ : String → ℂ,
        (∀ c ∈ rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.conditions,
          ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
        ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x)
          rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.body :=
  sextic_variant_applies true _

end OSR.Rubi
