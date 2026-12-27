module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuartic
public import OSR.Toolkit.RuleApplicability
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real rational primitives for centered quartics

Use real logarithms of absolute values for positive discriminant. The real
arctangent difference is finite for nonzero `k`; at `k=0` cancel the common
square and use just the first arctangent. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four

/-- No variable denominator occurs except inside a logarithm of a quartic factor. -/
def centeredQuarticRealExpr (general positive zero : Bool) : Expr :=
  let p := centeredQuarticDataExpr general
  let M := Expr.app2 .mul; let A := Expr.app2 .add; let S := Expr.app2 .sub; let D := Expr.app2 .div
  let sq := fun x => Expr.pow x (.int 2)
  let C := Expr.var "C"; let e := Expr.var "e"
  let y := A (.var "x") p.shift
  let q := D (.app2 .root (if positive then p.discr else .app1 .neg p.discr) (.int 2)) C
  if positive then
    let U := A (M (M (.int 2) e) (S (sq y) p.k)) (M p.j y)
    let logAbs := fun v => Expr.app1 .ln (.app1 .abs v)
    M C (D (S (logAbs (S U (M q y))) (logAbs (A U (M q y)))) q)
  else
    let T := A p.j (M (M (.int 2) e) y)
    let L := A (A (A (M e (sq y)) (M p.j y)) p.l) (M (M (.int 2) e) p.k)
    let F := Expr.app1 .arctan (D T q)
    let G := Expr.app1 .arctan (D (S T (D (M (M (.int 2) y) L) p.k)) q)
    M C (D (M (.int 2) (if zero then F else S F G)) q)

def centeredQuarticRealRule (general positive zero : Bool) (suffix : String) : CalculusRule :=
  let r := centeredQuarticRule general positive
  { r with
    id := r.id ++ suffix
    conditions := r.conditions ++ (if positive || !general then [] else
      [if zero then .eq (centeredQuarticDataExpr true).k (.int 0)
      else .ne (centeredQuarticDataExpr true).k (.int 0)])
    result := centeredQuarticRealExpr general positive zero }

/-- The real logarithm handles both signs of the quadratic factors. -/
def rubi01_03_02Rule010QuadraticOverQuarticClosedFormRealLogarithm : CalculusRule :=
  centeredQuarticRealRule true true false "RealLogarithm"

/-- The binomial specialization of the same full-domain logarithm. -/
def rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormRealLogarithm : CalculusRule :=
  centeredQuarticRealRule false true false "RealLogarithm"

/-- The two-arctangent form when the centered numerator has nonzero constant term. -/
def rubi01_03_02Rule012QuadraticOverQuarticClosedFormCenteredArctangents : CalculusRule :=
  centeredQuarticRealRule true false false "CenteredArctangents"

/-- When the numerator has a double root, cancel its square from the denominator. -/
def rubi01_03_02Rule012QuadraticOverQuarticClosedFormSingleArctangent : CalculusRule :=
  centeredQuarticRealRule true false true "SingleArctangent"

private def centeredQuarticRealPrimitive (general positive zero : Bool) (v : String → ℝ) (x : ℝ) : ℝ :=
  let p := centeredQuarticData general v
  let y := x + p.shift
  let e := v "e"; let C := v "C"
  let q := Real.sqrt (if positive then p.discr else -p.discr) / C
  if positive then
    let U := centeredQuarticU e p.j p.k y
    C * ((Real.log |U - q * y| - Real.log |U + q * y|) / q)
  else
    let F := Real.arctan ((p.j + 2 * e * y) / q)
    let G := Real.arctan (centeredQuarticAtanArg e p.j p.l p.k y / q)
    C * (2 * (if zero then F else F - G) / q)

private theorem real_expr_integer_exponents (general positive zero : Bool) :
    hasOnlyIntegerLiteralExponents (centeredQuarticRealExpr general positive zero) = true := by
  cases general <;> cases positive <;> cases zero <;> rfl

private theorem centered_quartic_real_eval (general positive zero : Bool) (v : String → ℝ) (x : ℝ) :
    evalWithPowers .real PowerExtension.real (Function.update v "x" x) (centeredQuarticRealExpr general positive zero) =
      centeredQuarticRealPrimitive general positive zero v x := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
    (real_expr_integer_exponents general positive zero)).1.1]
  cases general <;> cases positive <;> cases zero <;>
    simp [centeredQuarticRealExpr, centeredQuarticDataExpr, centeredQuarticRealPrimitive, centeredQuarticData,
      centeredQuarticU, centeredQuarticL, centeredQuarticAtanArg, eval, FieldInterpretation.real, zpow_natCast,
      -Real.sqrt_div, -Real.sqrt_div']

private theorem centered_quartic_real_defined (general positive zero : Bool) (v : String → ℝ) (x : ℝ)
    (hC : v "C" ≠ 0) (hD : 0 < if positive then (centeredQuarticData general v).discr else -(centeredQuarticData general v).discr)
    (hk : positive = false → zero = false → (centeredQuarticData general v).k ≠ 0)
    (hlog : let p := centeredQuarticData general v; let y := x + p.shift
      let q := Real.sqrt p.discr / v "C"
      positive = true → centeredQuarticU (v "e") p.j p.k y - q * y ≠ 0 ∧
        centeredQuarticU (v "e") p.j p.k y + q * y ≠ 0) :
    DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) (centeredQuarticRealExpr general positive zero) := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
    (real_expr_integer_exponents general positive zero)).2.1]
  have hq := (Real.sqrt_pos.2 hD).ne'
  have hh := hD.le
  have hn : (2 : ℝ) * v "C" ≠ 0 := mul_ne_zero (by norm_num) hC
  cases general <;> cases positive <;> cases zero <;>
    simp [centeredQuarticRealExpr, centeredQuarticDataExpr, centeredQuarticData, centeredQuarticU,
      Defined, eval, FieldInterpretation.real, zpow_natCast, hC, hn, -Real.sqrt_div, -Real.sqrt_div'] at hk hlog hq hh ⊢ <;>
    simp_all [abs_pos]

private theorem centered_quartic_real_proof (general positive zero : Bool) (v : String → ℝ) (t : ℝ)
    (hc : ∀ c ∈ (centeredQuarticRule general positive).conditions, ConditionHoldsWithPowers .real PowerExtension.real v c)
    (hk : positive = false → if zero then (centeredQuarticData general v).k = 0 else (centeredQuarticData general v).k ≠ 0)
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers .real PowerExtension.real (Function.update v "x" x)
      (centeredQuarticRule general positive).body) :
    (∀ᶠ x in 𝓝 t, DefinedWithPowers .real PowerExtension.real (Function.update v "x" x)
      (centeredQuarticRealExpr general positive zero)) ∧
    HasDerivAt (fun x => evalWithPowers .real PowerExtension.real (Function.update v "x" x)
      (centeredQuarticRealExpr general positive zero))
      (evalWithPowers .real PowerExtension.real (Function.update v "x" t) (centeredQuarticRule general positive).body) t := by
  obtain ⟨hC, he, _, hcs, hD⟩ := centered_quartic_read_conditions _ PowerDerivativeLaws.real general positive v hc
  obtain ⟨hn, hd, hdisc⟩ := centered_quartic_normalize general v hC hcs
  let p := centeredQuarticData general v
  let q := Real.sqrt (if positive then p.discr else -p.discr) / v "C"
  have hD' : 0 < if positive then p.discr else -p.discr := by
    cases positive
    · exact neg_pos.mpr hD
    · exact hD
  have hq0 : q ≠ 0 := div_ne_zero (Real.sqrt_pos.2 hD').ne' hC
  have hq : q ^ 2 = if positive then centeredQuarticDiscr (v "e") p.j p.l p.k else
      -centeredQuarticDiscr (v "e") p.j p.l p.k := by
    dsimp only [q]
    rw [div_pow, Real.sq_sqrt hD'.le]
    change p.discr = _ at hdisc
    rw [hdisc]
    cases positive <;> simp <;> field_simp <;> rfl
  have hbody := fun x => centered_quartic_read_body _ PowerDerivativeLaws.real general positive v x
  have hF' : ∀ᶠ x in 𝓝 t, centeredQuartic (v "e") p.j p.l p.k (x + p.shift) ≠ 0 :=
    hF.mono fun x hx => hd x ▸ (hbody x).1.mp hx
  refine ⟨?_, ?_⟩
  · filter_upwards [hF'] with x hx
    apply centered_quartic_real_defined general positive zero v x hC hD'
    · intro hf hz
      simpa only [hz, Bool.false_eq_true, ite_false] using hk hf
    · dsimp only
      intro hp
      have hq' : (Real.sqrt p.discr / v "C") ^ 2 = centeredQuarticDiscr (v "e") p.j p.l p.k := by
        simpa only [q, hp, ite_true] using hq
      have hf := centered_quartic_factor (y := x + p.shift) hq'
      have hz := hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) he) hx
      exact ⟨right_ne_zero_of_mul hz, left_ne_zero_of_mul hz⟩
  · simp only [centered_quartic_real_eval, (hbody t).2, hn t, hd t]
    have dy := (hasDerivAt_id' t).add_const p.shift
    cases positive
    · cases zero
      · have h := hasDerivAt_centered_quartic_atan he (hk rfl) hq0 hq hF'.self_of_nhds
        refine ((h.comp t dy).const_mul (v "C")).congr_deriv ?_
        rw [mul_one, mul_div_assoc]
      · have h0 : p.k = 0 := hk rfl
        have hq' : q ^ 2 = -centeredQuarticDiscr (v "e") p.j p.l 0 := h0 ▸ hq
        have hp : centeredQuartic (v "e") p.j p.l 0 (t + p.shift) ≠ 0 := h0 ▸ hF'.self_of_nhds
        have h := hasDerivAt_centered_quartic_atan_zero hq0 hq' hp
        refine ((h.comp t dy).const_mul (v "C")).congr_deriv ?_
        rw [h0, add_zero, mul_one, mul_div_assoc]
    · have h := hasDerivAt_centered_quartic_log_real he hq0 hq hF'.self_of_nhds
      refine (((h.comp t dy).const_mul (v "C")).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
      · rw [mul_one, mul_div_assoc]
      · simp [centeredQuarticRealPrimitive, p, q, Function.comp_def, Real.log_abs]

private theorem centered_quartic_real_holds (general positive zero : Bool) (suffix : String)
    (hz : general = false → zero = false) :
    (centeredQuarticRealRule general positive zero suffix).HoldsOffAllCuts .real := by
  have hshape : (centeredQuarticRule general positive).shape = .antideriv := by
    cases general <;> cases positive <;> rfl
  have hx : (centeredQuarticRule general positive).x = "x" := by
    cases general <;> cases positive <;> rfl
  simp only [CalculusRule.HoldsOffAllCuts, centeredQuarticRealRule, hshape, hx]
  change AntiderivativeHoldsForAllExponents .real PowerExtension.real "x"
    (centeredQuarticRealRule general positive zero suffix).conditions (centeredQuarticRule general positive).body
    (centeredQuarticRealExpr general positive zero)
  intro v hc t hF
  have hc' : ∀ c ∈ (centeredQuarticRule general positive).conditions, ConditionHoldsWithPowers .real PowerExtension.real v c :=
    fun c h => hc c (List.mem_append_left _ h)
  apply centered_quartic_real_proof general positive zero v t hc' _ hF
  intro hp
  subst positive
  cases general
  · have hzero : zero = false := hz rfl
    subst zero
    obtain ⟨hC, _, ha, hcs, _⟩ := centered_quartic_read_conditions _ PowerDerivativeLaws.real false false v hc'
    obtain ⟨_, hd, _⟩ := centered_quartic_normalize false v hC hcs
    intro hk
    apply ha
    change v "A" / v "C" - (0 / (2 * v "C")) ^ 2 = 0 at hk
    simp only [zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hk
    simpa [centeredQuarticDenom, centeredQuarticData, centeredQuartic, hk] using hd 0
  have hg := hc (if zero then .eq (centeredQuarticDataExpr true).k (.int 0)
      else .ne (centeredQuarticDataExpr true).k (.int 0))
    (List.mem_append_right _ (List.mem_singleton_self _))
  cases zero <;>
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, centeredQuarticDataExpr, centeredQuarticData, Real.rpow_two] at hg ⊢ <;>
    exact hg.2

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormRealLogarithm_holds_real :
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormRealLogarithm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  centered_quartic_real_holds true true false _ (by simp)

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormRealLogarithm_holds_real :
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormRealLogarithm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  centered_quartic_real_holds false true false _ (by simp)

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormCenteredArctangents_holds_real :
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormCenteredArctangents.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  centered_quartic_real_holds true false false _ (by simp)

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormSingleArctangent_holds_real :
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormSingleArctangent.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  centered_quartic_real_holds true false true _ (by simp)

/-- Centered numerator `y²` and denominator `y²(y²+1)` with `y=x+1`. -/
def centeredQuarticDoubleRootSample {K : Type*} [Ring K] (s : String) : K :=
  if s = "B" ∨ s = "a" then 2 else if s = "b" then 6 else if s = "c" then 7
  else if s = "d" then 4 else 1

private theorem centered_real_applies (general positive zero : Bool) (suffix : String)
    (hz : zero = true → general = true ∧ positive = false) :
    RealRuleAppliesAt (centeredQuarticRealRule general positive zero suffix)
      (if zero then centeredQuarticDoubleRootSample else centeredQuarticSample general positive) 0 := by
  let v : String → ℝ := if zero then centeredQuarticDoubleRootSample else centeredQuarticSample general positive
  have hP : centeredQuarticDenom v 0 ≠ 0 := by
    cases general <;> cases positive <;> cases zero <;>
      norm_num [centeredQuarticDenom, v, centeredQuarticDoubleRootSample, centeredQuarticSample]
  refine ⟨?_, ?_⟩
  · intro c hc
    cases zero
    · cases general <;> cases positive <;>
        simp [centeredQuarticRealRule, centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
          rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
          rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm] at hc <;>
        (repeat' rcases hc with hc | hc) <;>
        norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real, v, centeredQuarticSample,
          centeredQuarticDataExpr, zpow_natCast]
    · obtain ⟨rfl, rfl⟩ := hz rfl
      simp [centeredQuarticRealRule, centeredQuarticRule, rubi01_03_02Rule012QuadraticOverQuarticClosedForm] at hc
      (repeat' rcases hc with hc | hc) <;>
        norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real, v, centeredQuarticDoubleRootSample,
          centeredQuarticDataExpr, zpow_natCast]
  · have hnear := (show ContinuousAt (fun x => centeredQuarticDenom v x) 0 by unfold centeredQuarticDenom; fun_prop)
      (isOpen_ne.mem_nhds hP)
    filter_upwards [hnear] with x hx
    change Defined FieldInterpretation.real (Function.update v "x" x) (centeredQuarticRule general positive).body
    rw [← (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (centered_quartic_body_only_integer_exponents general positive)).2.1]
    exact (centered_quartic_read_body _ PowerDerivativeLaws.real general positive v x).1.mpr hx

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormRealLogarithm_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule010QuadraticOverQuarticClosedFormRealLogarithm (centeredQuarticSample true true) 0 :=
  centered_real_applies true true false _ (by simp)

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormRealLogarithm_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormRealLogarithm (centeredQuarticSample false true) 0 :=
  centered_real_applies false true false _ (by simp)

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormCenteredArctangents_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule012QuadraticOverQuarticClosedFormCenteredArctangents (centeredQuarticSample true false) 0 :=
  centered_real_applies true false false _ (by simp)

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormSingleArctangent_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule012QuadraticOverQuarticClosedFormSingleArctangent centeredQuarticDoubleRootSample 0 :=
  centered_real_applies true false true _ (by simp)

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm (centeredQuarticSample false false) 0 :=
  centered_real_applies false false false "" (by simp)

/-- The printed binomial arctangent rule is valid over the reals: its coefficient equations already exclude `A=0`. -/
theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_holds_real :
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm.HoldsForAllExponents .real := by
  let r := rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm
  change AntiderivativeHoldsForAllExponents .real PowerExtension.real "x" r.conditions r.body r.result
  intro v hc t ht
  obtain ⟨hC, he, ha, hcs, hD⟩ := centered_quartic_read_conditions _ PowerDerivativeLaws.real false false v hc
  have hA : v "A" ≠ 0 := by
    intro h
    exact ha (by simpa [CenteredQuarticConstraints, h, hC] using hcs.2)
  let R := Real.sqrt (-(centeredQuarticData false v).discr)
  have hR : R ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne'
  have hdform : v "C" * (-(8 * v "A" * v "e" ^ 2) + v "C" * (v "d" ^ 2 + -(4 * v "c" * v "e"))) =
      v "C" * (-(2 * v "e" * (4 * v "A" * v "e")) + v "C" * (v "d" ^ 2 - 4 * v "c" * v "e")) := by ring
  obtain ⟨_, h⟩ := centered_quartic_real_proof false false false v t hc (fun _ => by
    simpa [centeredQuarticData] using div_ne_zero hA hC) ht
  have hi : hasOnlyIntegerLiteralExponents r.result = true := rfl
  have hv := fun x => evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real
    (Function.update v "x" x) hi
  refine ⟨.of_forall fun x => ?_, h.congr_of_eventuallyEq (.of_forall fun x => ?_)⟩
  · rw [(hv x).2.1]
    simp [r, rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, Defined, eval,
      FieldInterpretation.real, zpow_natCast, hA, hR, intValue_two]
    have hpos := (neg_pos.mpr hD).le
    rw [hdform]
    simpa [centeredQuarticData, R] using And.intro hpos (show R ≠ 0 from hR)
  · dsimp only

    rw [(hv x).1.1, centered_quartic_real_eval]
    simp [r, rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, eval,
      FieldInterpretation.real, centeredQuarticRealPrimitive, centeredQuarticData,
      zpow_natCast, R, -Real.sqrt_div, -Real.sqrt_div']
    rw [hdform, show √(-(v "C" * (-(2 * v "e" * (4 * v "A" * v "e")) +
      v "C" * (v "d" ^ 2 - 4 * v "c" * v "e")))) = R by simp [R, centeredQuarticData]]
    change 2 * v "C" ^ 2 * R⁻¹ * Real.arctan ((v "C" * v "d" + 2 * v "C" * v "e" * x) * R⁻¹) +
      2 * v "C" ^ 2 * R⁻¹ * Real.arctan (v "C" *
        (-(v "A" * v "d") + 2 * (v "c" * v "C" + v "A" * v "e") * x + 2 * v "C" * v "d" * x ^ 2 +
        2 * v "C" * v "e" * x ^ 3) * (R⁻¹ * (v "A")⁻¹)) = _
    have h₁ : (v "C" * v "d" + 2 * v "C" * v "e" * x) * R⁻¹ = (v "d" + 2 * v "e" * x) / (R / v "C") := by
      field_simp
    have h₂ : v "C" * (-(v "A" * v "d") + 2 * (v "c" * v "C" + v "A" * v "e") * x +
        2 * v "C" * v "d" * x ^ 2 + 2 * v "C" * v "e" * x ^ 3) * (R⁻¹ * (v "A")⁻¹) =
        -(centeredQuarticAtanArg (v "e") (v "d") (v "c") (v "A" / v "C") x / (R / v "C")) := by
      unfold centeredQuarticAtanArg centeredQuarticL
      field_simp
      ring
    rw [h₁, h₂, Real.arctan_neg]
    change _ = v "C" * (2 * (Real.arctan ((v "d" + 2 * v "e" * x) / (R / v "C")) -
      Real.arctan (centeredQuarticAtanArg (v "e") (v "d") (v "c") (v "A" / v "C") x / (R / v "C"))) / (R / v "C"))
    set F := Real.arctan ((v "d" + 2 * v "e" * x) / (R / v "C"))
    set G := Real.arctan (centeredQuarticAtanArg (v "e") (v "d") (v "c") (v "A" / v "C") x / (R / v "C"))
    rw [div_div_eq_mul_div]
    ring

end OSR.Rubi
