module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.ProofsQuarticTrinomialRationalReal
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Two complete complex logarithm atlases for Rubi §1.3.4 #15 and #16 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_complex_neg_one intValue_complex_two intValue_complex_three
  intValue_complex_four intValue_complex_six

/-- With `trinomial = false` the quadratic coefficient of the numerator is absent. -/
def quarticRationalSource (trinomial : Bool) : CalculusRule :=
  if trinomial then rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm
  else rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm

private def quarticRationalParams (trinomial : Bool) (env : String → ℂ) : ℂ × ℂ × ℂ :=
  quarticTrinomialParams (if trinomial then env else Function.update env "b" 0)

/-- The binomial parameters are the specialization with the middle coefficient zero. -/
def quarticBinomialParamsExpr : Expr × Expr × Expr :=
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let sub := Expr.app2 .sub
  let div := Expr.app2 .div
  let g := Expr.var "g"
  let A := div (.var "a") (.var "c")
  let u := div (.var "d") g
  let v := div (.var "f") g
  let H := sub (mul (.int 3) u) (mul A v)
  let J := mul (.int 6) A
  let m := div (mul (.int 2) H) J
  let β := add v (div (mul (mul (.int 2) A) J) H)
  (sub v β, m, β)

def quarticRationalParamsExpr (trinomial : Bool) : Expr × Expr × Expr :=
  if trinomial then quarticTrinomialParamsExpr else quarticBinomialParamsExpr

/-- The complex scale `i√β` uses the positive real square root of `β`. -/
def quarticRationalScaleExpr (trinomial : Bool) : Expr :=
  .app2 .mul (.app1 .exp (.app2 .div (.app1 .ln (.int (-1))) (.int 2)))
    (.app2 .root (quarticRationalParamsExpr trinomial).2.2 (.int 2))

def quarticRationalCutExpr (trinomial : Bool) (σ : ℤ) : Expr :=
  let (p,m,_) := quarticRationalParamsExpr trinomial
  let x := Expr.var "x"
  let mul := Expr.app2 .mul
  let U := Expr.app2 .add (mul (.int 2) (.pow x (.int 3))) (mul p x)
  let V := Expr.app2 .sub m (mul (.int 2) (.pow x (.int 2)))
  let TV := mul (quarticRationalScaleExpr trinomial) V
  mul (.int σ) (.app2 .div (.app2 .add U TV) (.app2 .sub U TV))

def quarticRationalLogExpr (trinomial : Bool) (σ : ℤ) : Expr :=
  .app2 .mul (.app2 .div (.var "c") (.var "g")) (.app2 .div (.app1 .ln (quarticRationalCutExpr trinomial σ))
    (.app2 .mul (.int 2) (quarticRationalScaleExpr trinomial)))

def quarticRationalComplexChart (trinomial : Bool) (σ : ℤ) (id description : String) : CalculusRule := { quarticRationalSource trinomial with
  id, description
  result := quarticRationalLogExpr trinomial σ
  offCutComplex := [quarticRationalCutExpr trinomial σ] }

/-- Integration of the trinomial quotient in the positive logarithm chart. -/
def rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm : CalculusRule :=
  quarticRationalComplexChart true 1 "integration.rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm"
    "Quartic trinomial over a sextic: logarithm of the cubic ratio"

/-- Integration of the trinomial quotient in the complementary logarithm chart. -/
def rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm : CalculusRule :=
  quarticRationalComplexChart true (-1) "integration.rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm"
    "Quartic trinomial over a sextic: logarithm of the negative cubic ratio"

/-- Integration of the binomial quotient in the positive logarithm chart. -/
def rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm : CalculusRule :=
  quarticRationalComplexChart false 1 "integration.rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm"
    "Quartic binomial over a sextic: logarithm of the cubic ratio"

/-- Integration of the binomial quotient in the complementary logarithm chart. -/
def rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm : CalculusRule :=
  quarticRationalComplexChart false (-1) "integration.rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm"
    "Quartic binomial over a sextic: logarithm of the negative cubic ratio"

private def quarticRationalMiddle (trinomial : Bool) (env : String → ℂ) : ℂ :=
  if trinomial then env "b" else 0

private def quarticRationalInputN (trinomial : Bool) (env : String → ℂ) (x : ℂ) : ℂ :=
  env "a" + quarticRationalMiddle trinomial env * x ^ 2 + env "c" * x ^ 4

private def quarticRationalInputD (env : String → ℂ) (x : ℂ) : ℂ :=
  env "d" + env "e" * x ^ 2 + env "f" * x ^ 4 + env "g" * x ^ 6

private def quarticRationalInputH (env : String → ℂ) : ℂ :=
  3 * (env "d" / env "g") - (env "a" / env "c") * (env "f" / env "g")

private def quarticRationalInputJ (trinomial : Bool) (env : String → ℂ) : ℂ :=
  6 * (env "a" / env "c") - (quarticRationalMiddle trinomial env / env "c") * (env "f" / env "g")

private theorem quartic_rational_complex_conditions (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hcs : ∀ c ∈ (quarticRationalSource trinomial).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    let p := (quarticRationalParams trinomial env).1
    let m := (quarticRationalParams trinomial env).2.1
    let β := (quarticRationalParams trinomial env).2.2
    env "c" ≠ 0 ∧ env "g" ≠ 0 ∧ quarticRationalInputH env ≠ 0 ∧ quarticRationalInputJ trinomial env ≠ 0 ∧ m ≠ 0 ∧
      β ∈ Complex.slitPlane ∧ (∀ x, quarticRationalInputN trinomial env x = env "c" * quarticCubicNum p m x) ∧
      (∀ x, quarticRationalInputD env x = env "g" * quarticCubicD p m β x) := by
  cases trinomial <;>
    (simp [quarticRationalSource, rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm,
      rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat, Complex.cpow_neg_one, Expr.closed, -Complex.add_re, -Complex.add_im,
      -Complex.mul_re, -Complex.mul_im, -Complex.neg_re, -Complex.neg_im, -Complex.inv_re, -Complex.inv_im,
      -Complex.sub_re, -Complex.sub_im] at hcs)
  · obtain ⟨h₁, h₂, hH, hβ, ha, hc, hd, _, _, hg⟩ := hcs
    have h := quartic_trinomial_raw (a := env "a") (b := 0) (e := env "e") (f := env "f") hc hd hg
      (by simpa only [sub_eq_add_neg] using hH) (by simpa using mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 ha)) hg)
      (by linear_combination h₁) (by linear_combination h₂)
    obtain ⟨hH', hJ, hm, _, hn, hD, hβ'⟩ := h
    simp only [quarticRationalParams, Bool.false_eq_true, ite_false, quarticTrinomialParams, Function.update,
      quarticRationalInputH, quarticRationalInputJ, quarticRationalMiddle, quarticRationalInputN, quarticRationalInputD]
    refine ⟨hc, hg, hH', hJ, hm, Or.inl ?_, hn, hD⟩
    change 0 < (env "f" / env "g" + 2 * (env "a" / env "c") *
      (6 * (env "a" / env "c") - quarticRationalMiddle false env / env "c" * (env "f" / env "g")) / quarticRationalInputH env).re
    simp only [quarticRationalMiddle, Bool.false_eq_true, ite_false, ite_true, quarticRationalInputH]
    rw [hβ']
    simpa only [div_eq_mul_inv, sub_eq_add_neg, mul_inv_rev, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm,
      mul_zero, zero_mul, sub_zero, add_zero, neg_zero] using hβ.2.2
  · obtain ⟨h₁, h₂, hH, _, hQ, hβ, _, _, hc, hd, _, _, hg⟩ := hcs
    have h := quartic_trinomial_raw (a := env "a") (b := env "b") (e := env "e") (f := env "f") hc hd hg
      (by simpa only [sub_eq_add_neg] using hH) (by simpa only [sub_eq_add_neg, neg_mul, mul_neg] using hQ)
      (by linear_combination h₁) (by linear_combination h₂)
    obtain ⟨hH', hJ, hm, _, hn, hD, hβ'⟩ := h
    refine ⟨hc, hg, hH', hJ, hm, Or.inl ?_, hn, hD⟩
    change 0 < (env "f" / env "g" + 2 * (env "a" / env "c") *
      (6 * (env "a" / env "c") - quarticRationalMiddle true env / env "c" * (env "f" / env "g")) / quarticRationalInputH env).re
    simp only [quarticRationalMiddle, Bool.false_eq_true, ite_false, ite_true, quarticRationalInputH]
    rw [hβ']
    simpa only [div_eq_mul_inv, sub_eq_add_neg, mul_inv_rev, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using hβ.2.2

private theorem quartic_complex_rational_body_domain (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalSource trinomial).body ↔ quarticRationalInputD env x ≠ 0 := by
  cases trinomial
  all_goals
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
      (e := (quarticRationalSource _).body) rfl).2.1]
    simp [quarticRationalSource, rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm,
      rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, Defined, eval, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, zpow_natCast, Function.update, quarticRationalInputD]

private theorem quartic_complex_rational_body_eval (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalSource trinomial).body = quarticRationalInputN trinomial env x / quarticRationalInputD env x := by
  cases trinomial
  all_goals
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
      (e := (quarticRationalSource _).body) rfl).1.1]
    simp [quarticRationalSource, rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm,
      rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, eval, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, zpow_natCast, Function.update, quarticRationalInputD, quarticRationalInputN,
      quarticRationalMiddle, div_eq_mul_inv]

private def quarticRationalScale (β : ℂ) : ℂ := Complex.I * ComplexFunctions.sqrt β

private theorem quartic_rational_scale_sq (β : ℂ) : quarticRationalScale β ^ 2 = -β := by
  rw [quarticRationalScale, mul_pow, Complex.I_sq, show ComplexFunctions.sqrt β ^ 2 = β from Complex.cpow_ofNat_inv_pow β 2, neg_one_mul]

private theorem quartic_rational_scale_ne_zero {β : ℂ} (hβ : β ∈ Complex.slitPlane) : quarticRationalScale β ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hβ))

private theorem exp_log_neg_one_half : Complex.exp (Complex.log (-1) / 2) = Complex.I := by
  rw [Complex.log_neg_one, show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

private theorem quartic_rational_scale_eval (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) :
    eval (FieldInterpretation.complex.withHeadInterpretation E) (Function.update env "x" x) (quarticRationalScaleExpr trinomial) =
      quarticRationalScale (quarticRationalParams trinomial env).2.2 := by
  cases trinomial <;> simp [quarticRationalScaleExpr, quarticRationalParamsExpr, quarticTrinomialParamsExpr,
    quarticBinomialParamsExpr, quarticRationalScale, quarticRationalParams, quarticTrinomialParams, eval,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Function.update, exp_log_neg_one_half]

private theorem quartic_rational_cut_literal (trinomial : Bool) (σ : ℤ) :
    hasOnlyIntegerLiteralExponents (quarticRationalCutExpr trinomial σ) = true := by cases trinomial <;> rfl

private theorem quartic_rational_result_literal (trinomial : Bool) (σ : ℤ) :
    hasOnlyIntegerLiteralExponents (quarticRationalLogExpr trinomial σ) = true := by cases trinomial <;> rfl

private theorem quartic_rational_cut_eval_plain (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ) :
    eval (FieldInterpretation.complex.withHeadInterpretation E) (Function.update env "x" x) (quarticRationalCutExpr trinomial σ) =
      let p := (quarticRationalParams trinomial env).1
      let m := (quarticRationalParams trinomial env).2.1
      let β := (quarticRationalParams trinomial env).2.2
      (σ : ℂ) * quarticCubicRatio p m (quarticRationalScale β) x := by
  cases trinomial <;> simp [quarticRationalCutExpr, quarticRationalParamsExpr, quarticBinomialParamsExpr, quarticTrinomialParamsExpr,
    quarticRationalParams, quarticTrinomialParams, quarticCubicRatio, quarticCubicU, quarticCubicV,
    quarticRationalScaleExpr, quarticRationalScale, exp_log_neg_one_half, eval, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, Function.update, zpow_natCast]

private theorem quartic_rational_cut_eval (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalCutExpr trinomial σ) =
      let p := (quarticRationalParams trinomial env).1
      let m := (quarticRationalParams trinomial env).2.1
      let β := (quarticRationalParams trinomial env).2.2
      (σ : ℂ) * quarticCubicRatio p m (quarticRationalScale β) x := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (quartic_rational_cut_literal trinomial σ)).1.1]
  exact quartic_rational_cut_eval_plain trinomial E env x σ

private theorem quartic_rational_result_eval (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalLogExpr trinomial σ) =
      let p := (quarticRationalParams trinomial env).1
      let m := (quarticRationalParams trinomial env).2.1
      let β := (quarticRationalParams trinomial env).2.2
      env "c" / env "g" * (Complex.log ((σ : ℂ) * quarticCubicRatio p m (quarticRationalScale β) x) / (2 * quarticRationalScale β)) := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (quartic_rational_result_literal trinomial σ)).1.1]
  let e := Function.update env "x" x
  change e "c" / e "g" * (Complex.log (eval _ e (quarticRationalCutExpr trinomial σ)) /
    (2 * eval _ e (quarticRationalScaleExpr trinomial))) = _
  rw [quartic_rational_cut_eval_plain trinomial E env x σ, quartic_rational_scale_eval]
  cases trinomial <;> rfl

private theorem quartic_rational_cut_domain (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ)
    (hcs : ∀ c ∈ (quarticRationalSource trinomial).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hx : quarticRationalInputD env x ≠ 0) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalCutExpr trinomial σ) := by
  obtain ⟨hc, hg, hH, hJ, _, hβ, _, hd⟩ := quartic_rational_complex_conditions trinomial E env hcs
  let p := (quarticRationalParams trinomial env).1
  let m := (quarticRationalParams trinomial env).2.1
  let β := (quarticRationalParams trinomial env).2.2
  have hD : quarticCubicD p m β x ≠ 0 := by rw [hd x] at hx; exact right_ne_zero_of_mul hx
  have hgood : quarticCubicU p x - quarticRationalScale β * quarticCubicV m x ≠ 0 :=
    right_ne_zero_of_mul ((quartic_cubic_factor (p := p) (m := m) (x := x) (quartic_rational_scale_sq β)).symm ▸
      mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hD)
  cases trinomial
  all_goals
    rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
      (e := quarticRationalCutExpr _ σ) rfl).2.1]
    simp [quarticRationalInputH, quarticRationalInputJ, quarticRationalMiddle, p, m, β, quarticRationalParams, quarticTrinomialParams,
      quarticCubicU, quarticCubicV, quarticRationalScale, Function.update] at hH hJ hβ hgood
    simp [quarticRationalCutExpr, quarticRationalParamsExpr, quarticBinomialParamsExpr, quarticTrinomialParamsExpr,
      quarticRationalScaleExpr, Defined, eval, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Function.update, zpow_natCast, hc, hg, hH, hJ, hβ, hgood, exp_log_neg_one_half, quarticRationalScale]

private theorem quartic_rational_scale_domain (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ)
    (hcs : ∀ c ∈ (quarticRationalSource trinomial).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    Defined (FieldInterpretation.complex.withHeadInterpretation E) (Function.update env "x" x) (quarticRationalScaleExpr trinomial) := by
  obtain ⟨hc, hg, hH, hJ, _, hβ, _, _⟩ := quartic_rational_complex_conditions trinomial E env hcs
  cases trinomial
  all_goals
    simp [quarticRationalInputH, quarticRationalInputJ, quarticRationalMiddle, quarticRationalParams, quarticTrinomialParams,
      Function.update] at hH hJ hβ
    simp [quarticRationalScaleExpr, quarticRationalParamsExpr, quarticBinomialParamsExpr, quarticTrinomialParamsExpr,
      Defined, eval, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Function.update, hc, hg, hH, hJ, hβ]

private theorem quartic_rational_result_domain (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ)
    (hcs : ∀ c ∈ (quarticRationalSource trinomial).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hC : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalCutExpr trinomial σ))
    (hL : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalCutExpr trinomial σ) ≠ 0) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalLogExpr trinomial σ) := by
  obtain ⟨_, hg, _, _, _, hβ, _, _⟩ := quartic_rational_complex_conditions trinomial E env hcs
  let K := PowerDerivativeLaws.complexWithHeads E
  have hc := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K (Function.update env "x" x)
    (quartic_rational_cut_literal trinomial σ)
  rw [hc.2.1] at hC
  rw [hc.1.1] at hL
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _ (quartic_rational_result_literal trinomial σ)).2.1]
  have hsd := quartic_rational_scale_domain trinomial E env x hcs
  have hs : eval (FieldInterpretation.complex.withHeadInterpretation E) (Function.update env "x" x) (quarticRationalScaleExpr trinomial) ≠ 0 := by
    rw [quartic_rational_scale_eval]
    exact quartic_rational_scale_ne_zero hβ
  refine ⟨⟨trivial, trivial, ?_⟩, ⟨⟨hC, hL⟩, ⟨trivial, hsd⟩, ?_⟩⟩
  · simpa [eval, Function.update] using hg
  · exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hs

private theorem quartic_cubic_num_eventually_ne_zero (p m t : ℂ) :
    ∀ᶠ x in 𝓝[≠] t, quarticCubicNum p m x ≠ 0 := by
  let P : Polynomial ℂ := Polynomial.X ^ 4 - Polynomial.C ((p + 3 * m) / 2) * Polynomial.X ^ 2 - Polynomial.C (m * p / 4)
  have hP : P ≠ 0 := by
    intro h
    have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff 4) h
    norm_num [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at hc
  have hfinite := (Polynomial.finite_setOfPred_isRoot hP).sdiff (t := {t})
  have hclosed := hfinite.isClosed
  have hnear := hclosed.isOpen_compl.mem_nhds (show t ∈ ({x | P.IsRoot x} \ {t})ᶜ by simp)
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin (s := {t}ᶜ)] with x hx hxt
  have hx' : ¬P.IsRoot x := fun h => hx ⟨h, hxt⟩
  simpa [Polynomial.IsRoot, P, quarticCubicNum] using hx'

private theorem quartic_cubic_ratio_ne_zero {p m β x : ℂ} (hD : quarticCubicD p m β x ≠ 0) :
    quarticCubicRatio p m (quarticRationalScale β) x ≠ 0 := by
  have hh := quartic_cubic_factor (p := p) (m := m) (x := x) (quartic_rational_scale_sq β)
  have hd : 4 * quarticCubicD p m β x ≠ 0 := mul_ne_zero (by norm_num) hD
  rw [← hh] at hd
  exact div_ne_zero (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd)

private theorem quartic_rational_cuts_thin (trinomial : Bool) (E : HeadInterpretation ℂ) (σ : ℤ) (hσ : (σ : ℂ) ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      (quarticRationalSource trinomial).conditions (quarticRationalSource trinomial).body [quarticRationalCutExpr trinomial σ] := by
  refine branchCutsAreThin_of_frequently_nonzero_derivative fun env hcs t hF _ he => ?_
  obtain rfl := List.mem_singleton.1 he
  let p := (quarticRationalParams trinomial env).1
  let m := (quarticRationalParams trinomial env).2.1
  let β := (quarticRationalParams trinomial env).2.2
  obtain ⟨_, _, _, _, _, hβ, _, hd⟩ := quartic_rational_complex_conditions trinomial E env hcs
  have hF' := hF.mono fun w hw => (quartic_complex_rational_body_domain trinomial E env w).1 hw
  have hD : ∀ᶠ w in 𝓝 t, quarticCubicD p m β w ≠ 0 := hF'.mono fun w hw => by rw [hd w] at hw; exact right_ne_zero_of_mul hw
  have hdef := hF'.mono fun w hw => quartic_rational_cut_domain trinomial E env w σ hcs hw
  have hder (w : ℂ) (hw : quarticCubicD p m β w ≠ 0) :=
    (hasDerivAt_quarticCubicRatio (quartic_rational_scale_sq β) hw).const_mul (σ : ℂ)
  have hcont : ∀ᶠ w in 𝓝 t, ContinuousAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (quarticRationalCutExpr trinomial σ)) w := by
    simp only [quartic_rational_cut_eval]
    exact hD.mono fun w hw => (hder w hw).continuousAt
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
  apply Filter.Eventually.frequently
  filter_upwards [quartic_cubic_num_eventually_ne_zero p m t, nhdsWithin_le_nhds hD,
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 hdef), nhdsWithin_le_nhds (eventually_eventually_nhds.2 hcont)] with w hw hDw hdefw hcontw
  refine ⟨hdefw, hcontw, (σ : ℂ) * (2 * quarticRationalScale β * quarticCubicNum p m w / quarticCubicD p m β w *
    quarticCubicRatio p m (quarticRationalScale β) w), ?_, ?_⟩
  · exact mul_ne_zero hσ (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (quartic_rational_scale_ne_zero hβ)) hw) hDw)
      (quartic_cubic_ratio_ne_zero hDw))
  · simpa only [quartic_rational_cut_eval] using hder w hDw

private theorem quartic_rational_holds_chart (trinomial : Bool) (E : HeadInterpretation ℂ) (σ : ℤ) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" (quarticRationalSource trinomial).conditions
      (undefinedOnBranchCutsOf (quarticRationalSource trinomial).body [quarticRationalCutExpr trinomial σ])
      (quarticRationalLogExpr trinomial σ) := by
  intro env hcs t ht
  let p := (quarticRationalParams trinomial env).1
  let m := (quarticRationalParams trinomial env).2.1
  let β := (quarticRationalParams trinomial env).2.2
  obtain ⟨_, _, _, _, _, hβ, hn, hd⟩ := quartic_rational_complex_conditions trinomial E env hcs
  have hF := ht.mono fun w hw => (quartic_complex_rational_body_domain trinomial E env w).1
    ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2 _ (List.mem_singleton_self _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hC] with w hw
    exact quartic_rational_result_domain trinomial E env w σ hcs hw.1 (Complex.slitPlane_ne_zero hw.2)
  · simp only [evalWithPowers_undefinedOnBranchCutsOf, quartic_complex_rational_body_eval, quartic_rational_result_eval, hn, hd]
    have hD : quarticCubicD p m β t ≠ 0 := right_ne_zero_of_mul (hd t ▸ hF.self_of_nhds)
    have hL : (σ : ℂ) * quarticCubicRatio p m (quarticRationalScale β) t ∈ Complex.slitPlane :=
      (quartic_rational_cut_eval trinomial E env t σ) ▸ hC.self_of_nhds.2
    have d := hasDerivAt_quartic_rational_log (quartic_rational_scale_sq β) (quartic_rational_scale_ne_zero hβ) hD hL
    refine (d.const_mul (env "c" / env "g")).congr_deriv ?_
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- For either source rule and every admissible set of coefficients, the two logarithm charts
leave no common cut in the domain of the original rational function. -/
theorem quartic_rational_complex_charts_cover (trinomial : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hcs : ∀ c ∈ (quarticRationalSource trinomial).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (x : ℂ) (hx : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalSource trinomial).body) :
    let L := fun σ => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRationalCutExpr trinomial σ)
    L 1 ∈ Complex.slitPlane ∨ L (-1) ∈ Complex.slitPlane := by
  obtain ⟨_, _, _, _, _, _, _, hd⟩ := quartic_rational_complex_conditions trinomial E env hcs
  have hx' := (quartic_complex_rational_body_domain trinomial E env x).1 hx
  rw [hd x] at hx'
  simpa only [quartic_rational_cut_eval, Int.cast_one, Int.cast_neg, one_mul, neg_mul] using
    Complex.mem_slitPlane_or_neg_mem_slitPlane (quartic_cubic_ratio_ne_zero (right_ne_zero_of_mul hx'))

def rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm.heads : List HeadSemantics := []

theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm_holds_off_all_cuts :
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm.HoldsOffAllCutsWithHeads
      rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm.heads .complex :=
  ⟨by simp [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨quartic_rational_cuts_thin true E 1 (by norm_num), quartic_rational_holds_chart true E 1⟩⟩

def rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm.heads : List HeadSemantics := []

theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm_holds_off_all_cuts :
    rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm.HoldsOffAllCutsWithHeads
      rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm.heads .complex :=
  ⟨by simp [rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨quartic_rational_cuts_thin true E (-1) (by norm_num), quartic_rational_holds_chart true E (-1)⟩⟩

def rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm.heads : List HeadSemantics := []

theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm_holds_off_all_cuts :
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm.HoldsOffAllCutsWithHeads
      rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm.heads .complex :=
  ⟨by simp [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨quartic_rational_cuts_thin false E 1 (by norm_num), quartic_rational_holds_chart false E 1⟩⟩

def rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm.heads : List HeadSemantics := []

theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm_holds_off_all_cuts :
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm.HoldsOffAllCutsWithHeads
      rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm.heads .complex :=
  ⟨by simp [rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨quartic_rational_cuts_thin false E (-1) (by norm_num), quartic_rational_holds_chart false E (-1)⟩⟩

private def quarticRationalComplexSample (trinomial : Bool) (s : String) : ℂ :=
  if s = "a" then 1 else if s = "b" then -1 else
  if s = "c" then (if trinomial then 2 else 3) else if s = "d" then -1 else
  if s = "e" then (if trinomial then 3 else 4) else if s = "f" then (if trinomial then -2 else -5) else
  if trinomial then -1 else -2

private theorem quartic_rational_sample_conditions (trinomial : Bool) (E : HeadInterpretation ℂ) :
    ∀ c ∈ (quarticRationalSource trinomial).conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (quarticRationalComplexSample trinomial) c := by
  cases trinomial <;> norm_num [quarticRationalSource, rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedForm,
    rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedForm, quarticRationalComplexSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem quartic_rational_sample_value (trinomial : Bool) :
    let p := (quarticRationalParams trinomial (quarticRationalComplexSample trinomial)).1
    let m := (quarticRationalParams trinomial (quarticRationalComplexSample trinomial)).2.1
    let β := (quarticRationalParams trinomial (quarticRationalComplexSample trinomial)).2.2
    ∃ k : ℝ, 0 < k ∧ quarticCubicU p (1/2) = -3/4 ∧
      quarticRationalScale β * quarticCubicV m (1/2) = (k : ℂ) * Complex.I := by
  cases trinomial
  · refine ⟨Real.sqrt (9/2) / 6, by positivity, ?_, ?_⟩
    · norm_num [quarticRationalParams, quarticRationalComplexSample, quarticTrinomialParams, quarticCubicU, Function.update]
    · have hs : ComplexFunctions.sqrt (9/2) = ((Real.sqrt (9/2) : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using complex_sqrt_ofReal (show (0 : ℝ) ≤ 9/2 by norm_num)
      norm_num [quarticRationalParams, quarticRationalComplexSample, quarticTrinomialParams, quarticCubicV,
        Function.update, quarticRationalScale, hs, -Real.sqrt_div, -Real.sqrt_div']
      ring
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · norm_num [quarticRationalParams, quarticRationalComplexSample, quarticTrinomialParams, quarticCubicU, Function.update]
    · have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
      have hs : ComplexFunctions.sqrt 4 = 2 := by
        simpa only [h4, Complex.ofReal_ofNat] using complex_sqrt_ofReal (show (0 : ℝ) ≤ 4 by norm_num)
      norm_num [quarticRationalParams, quarticRationalComplexSample, quarticTrinomialParams, quarticCubicV,
        Function.update, quarticRationalScale, hs]
      ring

private theorem quartic_rational_sample_applies (trinomial : Bool) (E : HeadInterpretation ℂ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ env : String → ℂ, (∀ c ∈ (quarticRationalSource trinomial).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1/2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf (quarticRationalSource trinomial).body [quarticRationalCutExpr trinomial σ]) := by
  let env := quarticRationalComplexSample trinomial
  let p := (quarticRationalParams trinomial env).1
  let m := (quarticRationalParams trinomial env).2.1
  let β := (quarticRationalParams trinomial env).2.2
  have hcs := quartic_rational_sample_conditions trinomial E
  refine ⟨env, hcs, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hd⟩ := quartic_rational_complex_conditions trinomial E env hcs
  have hF : quarticRationalInputD env (1/2) ≠ 0 := by
    cases trinomial <;> norm_num [env, quarticRationalInputD, quarticRationalComplexSample]
  have hD : quarticCubicD p m β (1/2) ≠ 0 := right_ne_zero_of_mul (hd (1/2) ▸ hF)
  have hnearD : ∀ᶠ x in 𝓝 (1/2 : ℂ), quarticRationalInputD env x ≠ 0 :=
    (show ContinuousAt (quarticRationalInputD env) (1/2) from by unfold quarticRationalInputD; fun_prop)
      (isOpen_ne.mem_nhds hF)
  obtain ⟨k, hk, hu, hv⟩ := quartic_rational_sample_value trinomial
  have hL : (σ : ℂ) * quarticCubicRatio p m (quarticRationalScale β) (1/2) ∈ Complex.slitPlane := by
    change quarticCubicU p (1/2) = -3/4 at hu
    change quarticRationalScale β * quarticCubicV m (1/2) = (k : ℂ) * Complex.I at hv
    rw [quarticCubicRatio, hu, hv]
    have hpos : 0 < Complex.normSq (-3 / 4 - (k : ℂ) * Complex.I) := by
      apply Complex.normSq_pos.2
      intro h
      have he := congrArg Complex.re h
      norm_num [Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.normSq_apply] at he
    have hi : (((-3 / 4 + (k : ℂ) * Complex.I) / (-3 / 4 - (k : ℂ) * Complex.I)) : ℂ).im ≠ 0 := by
      rw [Complex.div_im, ← sub_div]
      apply div_ne_zero _ hpos.ne'
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]
      linarith
    rcases hσ with rfl | rfl <;> exact Or.inr (by simpa using hi)
  have hnearL := ((hasDerivAt_quarticCubicRatio (quartic_rational_scale_sq β) hD).const_mul (σ : ℂ)).continuousAt
    (Complex.isOpen_slitPlane.mem_nhds hL)
  filter_upwards [hnearD, hnearL] with w hw hwL
  exact (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
    ⟨(quartic_complex_rational_body_domain trinomial E env w).2 hw, by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨quartic_rational_cut_domain trinomial E env w σ hcs hw,
        (quartic_rational_cut_eval trinomial E env w σ).symm ▸ hwL⟩⟩

/-- This chart applies at `x = 1/2` with the coefficients of the original counterexample. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormComplexForm
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1/2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  quartic_rational_sample_applies true E 1 (.inl rfl)

/-- This chart applies at `x = 1/2` with the coefficients of the original counterexample. -/
theorem rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_04Rule015QuarticTrinomialOverPolynomialClosedFormNegativeComplexForm
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1/2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  quartic_rational_sample_applies true E (-1) (.inr rfl)

/-- This chart applies at `x = 1/2` with the coefficients of the original counterexample. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormComplexForm
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1/2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  quartic_rational_sample_applies false E 1 (.inl rfl)

/-- This chart applies at `x = 1/2` with the coefficients of the original counterexample. -/
theorem rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_04Rule016QuarticBinomialOverPolynomialClosedFormNegativeComplexForm
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1/2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  quartic_rational_sample_applies false E (-1) (.inr rfl)

end OSR.Rubi
