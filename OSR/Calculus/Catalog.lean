module

public import OSR.Calculus
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# The Calculus catalogue

The rules migrated from `OpenSymbolicRules/Calculus` (see `OSR.Calculus`), their proofs, the
v0.1 power rule's counterexample (`derivPow_counterexample`), the rules left out with the reason
(`unmigratedRules`), and the catalogue the exporter audits (`catalog`).  They live outside the core
module `OSR.Calculus`, which every rule module imports, so that editing them rebuilds only this
module and its few importers.
-/

namespace OSR.Calculus

open OSR Filter Topology
open OSR.Calculus

def locatorOfElementaryDerivative (n : Nat) : String := s!"calculus:2-derivatives/2.2-elementary-derivatives:{n}"
def locatorOfBasicLimit (n : Nat) : String := s!"calculus:1-limits/1.1-basic-limits:{n}"

def derivId : CalculusRule where
  id := "calculus.derivative.id"; legacyId := some (locatorOfElementaryDerivative 1); shape := .deriv; x := "x"
  body := variableX; result := integerOne; priority := 110
  description := "Derivative of the identity"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 1)

def derivSin : CalculusRule where
  id := "calculus.derivative.sin"; legacyId := some (locatorOfElementaryDerivative 2); shape := .deriv; x := "x"
  body := sineExpression variableX; result := cosineExpression variableX; priority := 120
  description := "Derivative of sine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 2)

def derivCos : CalculusRule where
  id := "calculus.derivative.cos"; legacyId := some (locatorOfElementaryDerivative 3); shape := .deriv; x := "x"
  body := cosineExpression variableX; result := productExpression (.int (-1)) (sineExpression variableX); priority := 130
  description := "Derivative of cosine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 3)

def derivExp : CalculusRule where
  id := "calculus.derivative.exp"; legacyId := some (locatorOfElementaryDerivative 4); shape := .deriv; x := "x"
  body := exponentialExpression variableX; result := exponentialExpression variableX; priority := 140
  description := "Derivative of the exponential"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 4)

def derivLn : CalculusRule where
  id := "calculus.derivative.ln"; legacyId := some (locatorOfElementaryDerivative 5); shape := .deriv; x := "x"
  body := logarithmExpression variableX; result := quotientExpression integerOne variableX; priority := 150
  description := "Derivative of the natural logarithm"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 5)

def derivTan : CalculusRule where
  id := "calculus.derivative.tan"; legacyId := some (locatorOfElementaryDerivative 6); shape := .deriv; x := "x"
  body := tangentExpression variableX; result := quotientExpression integerOne (squareExpression (cosineExpression variableX)); priority := 160
  description := "Derivative of tangent"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 6)

def derivArctan : CalculusRule where
  id := "calculus.derivative.arctan"; legacyId := some (locatorOfElementaryDerivative 10); shape := .deriv; x := "x"
  body := arctangentExpression variableX; result := quotientExpression integerOne (sumExpression integerOne (squareExpression variableX)); priority := 200
  description := "Derivative of the inverse tangent"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 10)

def limitSinDiv : CalculusRule where
  id := "calculus.limit.sin_div"; legacyId := some (locatorOfBasicLimit 2); shape := .limit; x := "x"
  body := quotientExpression (sineExpression variableX) variableX; result := integerOne; priority := 20
  description := "Limit of sin(x)/x at 0"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicLimit 2)

def limitTanDiv : CalculusRule where
  id := "calculus.limit.tan_div"; legacyId := some (locatorOfBasicLimit 3); shape := .limit; x := "x"
  body := quotientExpression (tangentExpression variableX) variableX; result := integerOne; priority := 30
  description := "Limit of tan(x)/x at 0"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicLimit 3)

def limitOneSubCosDivSq : CalculusRule where
  id := "calculus.limit.one_sub_cos_div_sq"; legacyId := some (locatorOfBasicLimit 4); shape := .limit; x := "x"
  body := quotientExpression (differenceExpression integerOne (cosineExpression variableX)) (squareExpression variableX); result := quotientExpression integerOne (.int 2); priority := 40
  description := "Limit of (1 - cos(x))/x^2 at 0"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicLimit 4)

def limitExpSubOneDiv : CalculusRule where
  id := "calculus.limit.exp_sub_one_div"; legacyId := some (locatorOfBasicLimit 5); shape := .limit; x := "x"
  body := quotientExpression (differenceExpression (exponentialExpression variableX) integerOne) variableX; result := integerOne; priority := 50
  description := "Limit of (exp(x) - 1)/x at 0"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicLimit 5)

def limitLogOneAddDiv : CalculusRule where
  id := "calculus.limit.log_one_add_div"; legacyId := some (locatorOfBasicLimit 6); shape := .limit; x := "x"
  body := quotientExpression (logarithmExpression (sumExpression integerOne variableX)) variableX; result := integerOne; priority := 60
  description := "Limit of log(1 + x)/x at 0"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicLimit 6)


def derivSinh : CalculusRule where
  id := "calculus.derivative.sinh"; legacyId := some (locatorOfElementaryDerivative 7); shape := .deriv; x := "x"
  body := unaryExpression .sinh variableX; result := unaryExpression .cosh variableX; priority := 170
  description := "Derivative of the hyperbolic sine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 7)

def derivCosh : CalculusRule where
  id := "calculus.derivative.cosh"; legacyId := some (locatorOfElementaryDerivative 8); shape := .deriv; x := "x"
  body := unaryExpression .cosh variableX; result := unaryExpression .sinh variableX; priority := 180
  description := "Derivative of the hyperbolic cosine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 8)

def derivTanh : CalculusRule where
  id := "calculus.derivative.tanh"; legacyId := some (locatorOfElementaryDerivative 9); shape := .deriv; x := "x"
  body := unaryExpression .tanh variableX; result := quotientExpression integerOne (squareExpression (unaryExpression .cosh variableX)); priority := 190
  description := "Derivative of the hyperbolic tangent"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 9)

def derivArctanh : CalculusRule where
  id := "calculus.derivative.arctanh"; legacyId := some (locatorOfElementaryDerivative 11); shape := .deriv; x := "x"
  body := unaryExpression .arctanh variableX; result := quotientExpression integerOne (differenceExpression integerOne (squareExpression variableX)); priority := 210
  description := "Derivative of the inverse hyperbolic tangent"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 11)

def derivArcsin : CalculusRule where
  id := "calculus.derivative.arcsin"; legacyId := some (locatorOfElementaryDerivative 12); shape := .deriv; x := "x"
  body := unaryExpression .arcsin variableX; result := quotientExpression integerOne (squareRootExpression (differenceExpression integerOne (squareExpression variableX))); priority := 220
  description := "Derivative of the inverse sine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 12)

def derivArccos : CalculusRule where
  id := "calculus.derivative.arccos"; legacyId := some (locatorOfElementaryDerivative 13); shape := .deriv; x := "x"
  body := unaryExpression .arccos variableX; result := quotientExpression integerNegativeOne (squareRootExpression (differenceExpression integerOne (squareExpression variableX))); priority := 230
  description := "Derivative of the inverse cosine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 13)

def derivCot : CalculusRule where
  id := "calculus.derivative.cot"; legacyId := some (locatorOfElementaryDerivative 14); shape := .deriv; x := "x"
  body := unaryExpression .cot variableX; result := quotientExpression integerNegativeOne (squareExpression (sineExpression variableX)); priority := 240
  description := "Derivative of cotangent"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 14)

def derivSec : CalculusRule where
  id := "calculus.derivative.sec"; legacyId := some (locatorOfElementaryDerivative 15); shape := .deriv; x := "x"
  body := unaryExpression .sec variableX; result := productExpression (unaryExpression .sec variableX) (tangentExpression variableX); priority := 250
  description := "Derivative of secant"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 15)

def derivCsc : CalculusRule where
  id := "calculus.derivative.csc"; legacyId := some (locatorOfElementaryDerivative 16); shape := .deriv; x := "x"
  body := unaryExpression .csc variableX; result := productExpression (productExpression integerNegativeOne (unaryExpression .csc variableX)) (unaryExpression .cot variableX); priority := 260
  description := "Derivative of cosecant"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 16)

def derivCoth : CalculusRule where
  id := "calculus.derivative.coth"; legacyId := some (locatorOfElementaryDerivative 17); shape := .deriv; x := "x"
  body := unaryExpression .coth variableX; result := quotientExpression integerNegativeOne (squareExpression (unaryExpression .sinh variableX)); priority := 270
  description := "Derivative of the hyperbolic cotangent"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 17)

def derivSech : CalculusRule where
  id := "calculus.derivative.sech"; legacyId := some (locatorOfElementaryDerivative 18); shape := .deriv; x := "x"
  body := unaryExpression .sech variableX; result := productExpression (productExpression integerNegativeOne (unaryExpression .sech variableX)) (unaryExpression .tanh variableX); priority := 280
  description := "Derivative of the hyperbolic secant"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 18)

def derivCsch : CalculusRule where
  id := "calculus.derivative.csch"; legacyId := some (locatorOfElementaryDerivative 19); shape := .deriv; x := "x"
  body := unaryExpression .csch variableX; result := productExpression (productExpression integerNegativeOne (unaryExpression .csch variableX)) (unaryExpression .coth variableX); priority := 290
  description := "Derivative of the hyperbolic cosecant"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 19)

def derivArcsinh : CalculusRule where
  id := "calculus.derivative.arcsinh"; legacyId := some (locatorOfElementaryDerivative 20); shape := .deriv; x := "x"
  body := unaryExpression .arcsinh variableX; result := quotientExpression integerOne (squareRootExpression (sumExpression integerOne (squareExpression variableX))); priority := 300
  description := "Derivative of the inverse hyperbolic sine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 20)

def derivArccosh : CalculusRule where
  id := "calculus.derivative.arccosh"; legacyId := some (locatorOfElementaryDerivative 21); shape := .deriv; x := "x"
  body := unaryExpression .arccosh variableX; result := quotientExpression integerOne (squareRootExpression (differenceExpression (squareExpression variableX) integerOne)); priority := 310
  description := "Derivative of the inverse hyperbolic cosine"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfElementaryDerivative 21)


def locatorOfBasicDerivative (n : Nat) : String := s!"calculus:2-derivatives/2.1-basic-derivatives:{n}"

/-- `limit(a, both_sides, λx. c) ⟶ c` for `c` free of `variableX`. -/
def limitConst : CalculusRule where
  id := "calculus.limit.const"; legacyId := some (locatorOfBasicLimit 1); shape := .limit; x := "x"
  point := .var "a"; body := .var "c"; result := .var "c"; independent := ["c"]; priority := 10
  description := "Limit of a constant"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicLimit 1)

/-- `diff(λx. c) ⟶ λx. 0` for `c` free of `variableX`. -/
def derivConst : CalculusRule where
  id := "calculus.derivative.const"; legacyId := some (locatorOfBasicDerivative 1); shape := .deriv; x := "x"
  body := .var "c"; result := .int 0; independent := ["c"]; priority := 70
  description := "Derivative of a constant"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicDerivative 1)

/-- `diff(λx. x^n) ⟶ λx. n x^(n - 1)` for `n` free of `variableX`: false at `n = 0`,
`variableX = 0` (`derivPow_counterexample`). -/
def derivPow : CalculusRule where
  id := "calculus.derivative.power"; legacyId := some (locatorOfBasicDerivative 2); shape := .deriv; x := "x"
  body := .pow variableX (.var "n"); result := productExpression (.var "n") (.pow variableX (sumExpression (.var "n") (.int (-1))))
  independent := ["n"]; priority := 80
  description := "Power rule"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicDerivative 2)

/-- The strengthened power rule: `derivPow` with the condition `n ≠ 0`
(Specification V1-R-005e), which excludes the counterexample. -/
def derivPowNonzero : CalculusRule where
  id := "calculus.derivative.power_nonzero"; legacyId := some (locatorOfBasicDerivative 2); shape := .deriv; x := "x"
  body := .pow variableX (.var "n"); result := productExpression (.var "n") (.pow variableX (sumExpression (.var "n") (.int (-1))))
  independent := ["n"]; conditions := [.ne (.var "n") (.int 0)]; priority := 80
  description := "Power rule, n ≠ 0"; provenance := provenanceFromCalculusRulesAndRubi (locatorOfBasicDerivative 2)

/-- v0.1 rules outside the fragment, with the reason. -/
def unmigratedRules : List (String × String) :=
  ([1, 2, 3].map fun n =>
    (s!"calculus:2-derivatives/2.3-structural-derivatives:{n}",
      "requires differentiability assumptions for the operands; the v0.1 rule has no such conditions, and its osr#Apply application is outside OSR v1"))

/-! ## Missing premises of the structural v0.1 rules

These are witnesses of a defined derivative of the composite with undefined
operand derivatives, not refutations of a `CalculusRule.Holds` statement: the
structural rules cannot yet be represented by `CalculusRule`. The witnesses use
`sqrt(x^2)`, which belongs to the existing real OpenMath fragment.
-/

private theorem sqrt_sq_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (x ^ 2)) 0 := by
  simpa only [Real.sqrt_sq_eq_abs] using not_differentiableAt_abs_zero

/-- A sum can be differentiable while neither operand is differentiable. -/
theorem hasDerivAt_add_and_not_differentiableAt_operands :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2) + -Real.sqrt (x ^ 2)) 0 0 ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (x ^ 2)) 0 ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => -Real.sqrt (x ^ 2)) 0 := by
  refine ⟨?_, sqrt_sq_not_differentiableAt_zero, ?_⟩
  · simpa only [add_neg_cancel] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · intro h
    exact sqrt_sq_not_differentiableAt_zero (by simpa using h.neg)

/-- A difference can be differentiable while its operands are not. -/
theorem hasDerivAt_sub_and_not_differentiableAt_operands :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2) - Real.sqrt (x ^ 2)) 0 0 ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (x ^ 2)) 0 := by
  refine ⟨?_, sqrt_sq_not_differentiableAt_zero⟩
  simpa only [sub_self] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- A product can be differentiable while its operands are not. -/
theorem hasDerivAt_mul_and_not_differentiableAt_operands :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2) * Real.sqrt (x ^ 2)) 0 0 ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (x ^ 2)) 0 := by
  refine ⟨?_, sqrt_sq_not_differentiableAt_zero⟩
  simp only [Real.sqrt_sq_eq_abs, abs_mul_abs_self]
  simpa only [pow_two, Nat.reduceSub, pow_one, mul_zero] using
    hasDerivAt_pow 2 (0 : ℝ)

/-! ## Proofs -/

/-- Unfold a derivative statement over `I`: introduce `env`, `t` and the
definedness hypothesis `hF`, and evaluate. -/
local macro "deriv_intro" r:ident i:ident : tactic => do
  let hF := Lean.mkIdent `hF
  let t := Lean.mkIdent `t
  let env := Lean.mkIdent `env
  `(tactic|
    (simp only [CalculusRule.Holds, $r:ident, DerivativeHoldsUnderConditions]
     intro $env:ident _ $t:ident $hF:ident
     simp only [Defined, eval, $i:ident, Function.update_self, intValue?_intCast] at $hF:ident ⊢
     simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_ofNat, Option.some.injEq,
       exists_eq_left', Int.reduceLT, false_implies, true_and, and_true] at $hF:ident ⊢))

theorem derivId_real : derivId.Holds .real := by
  deriv_intro derivId FieldInterpretation.real
  exact hasDerivAt_id' t

theorem derivId_complex : derivId.Holds .complex := by
  deriv_intro derivId FieldInterpretation.complex
  exact hasDerivAt_id' t

theorem derivSin_real : derivSin.Holds .real := by
  deriv_intro derivSin FieldInterpretation.real
  exact Real.hasDerivAt_sin t

theorem derivSin_complex : derivSin.Holds .complex := by
  deriv_intro derivSin FieldInterpretation.complex
  exact Complex.hasDerivAt_sin t

theorem derivCos_real : derivCos.Holds .real := by
  deriv_intro derivCos FieldInterpretation.real
  exact (Real.hasDerivAt_cos t).congr_deriv (by ring)

theorem derivCos_complex : derivCos.Holds .complex := by
  deriv_intro derivCos FieldInterpretation.complex
  exact (Complex.hasDerivAt_cos t).congr_deriv (by ring)

theorem derivExp_real : derivExp.Holds .real := by
  deriv_intro derivExp FieldInterpretation.real
  exact Real.hasDerivAt_exp t

theorem derivExp_complex : derivExp.Holds .complex := by
  deriv_intro derivExp FieldInterpretation.complex
  exact Complex.hasDerivAt_exp t

theorem derivLn_real : derivLn.Holds .real := by
  deriv_intro derivLn FieldInterpretation.real
  have ht : 0 < t := hF.self_of_nhds
  exact ⟨ht.ne', (Real.hasDerivAt_log ht.ne').congr_deriv (one_div t).symm⟩

theorem derivTan_real : derivTan.Holds .real := by
  deriv_intro derivTan FieldInterpretation.real
  have ht : Real.cos t ≠ 0 := hF.self_of_nhds
  exact ⟨pow_ne_zero 2 ht, Real.hasDerivAt_tan ht⟩

theorem derivTan_complex : derivTan.Holds .complex := by
  deriv_intro derivTan FieldInterpretation.complex
  have ht : Complex.cos t ≠ 0 := hF.self_of_nhds
  exact ⟨pow_ne_zero 2 ht, Complex.hasDerivAt_tan ht⟩

theorem derivArctan_real : derivArctan.Holds .real := by
  deriv_intro derivArctan FieldInterpretation.real
  exact ⟨by positivity, Real.hasDerivAt_arctan t⟩

/-- Unfold a limit statement over `I`. -/
local macro "limit_intro" r:ident i:ident : tactic =>
  `(tactic|
    (simp only [CalculusRule.Holds, $r:ident, LimitHolds]
     intro env _
     simp only [Defined, eval, $i:ident, Function.update_self, intValue?_intCast]
     simp only [Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_ofNat, Option.some.injEq,
       exists_eq_left', Int.reduceLT, false_implies, true_and, and_true]))

/-- The slope of `f` at `0` tends to `f'(0)`, written as `(f v - f 0) / v`. -/
private theorem tendsto_slope_zero_of_hasDerivAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {f' : 𝕜}
    (h : HasDerivAt f f' 0) : Tendsto (fun v => (f v - f 0) / v) (𝓝[≠] 0) (𝓝 f') := by
  have := h.tendsto_slope_zero
  simp only [zero_add, smul_eq_mul] at this
  exact this.congr fun v => by rw [div_eq_inv_mul]

theorem limitSinDiv_real : limitSinDiv.Holds .real := by
  limit_intro limitSinDiv FieldInterpretation.real
  simpa using tendsto_slope_zero_of_hasDerivAt (Real.hasDerivAt_sin 0)

theorem limitSinDiv_complex : limitSinDiv.Holds .complex := by
  limit_intro limitSinDiv FieldInterpretation.complex
  simpa using tendsto_slope_zero_of_hasDerivAt (Complex.hasDerivAt_sin 0)

theorem limitTanDiv_real : limitTanDiv.Holds .real := by
  limit_intro limitTanDiv FieldInterpretation.real
  simpa using tendsto_slope_zero_of_hasDerivAt (Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0))

theorem limitTanDiv_complex : limitTanDiv.Holds .complex := by
  limit_intro limitTanDiv FieldInterpretation.complex
  simpa using tendsto_slope_zero_of_hasDerivAt (Complex.hasDerivAt_tan (by simp : Complex.cos 0 ≠ 0))

theorem limitExpSubOneDiv_real : limitExpSubOneDiv.Holds .real := by
  limit_intro limitExpSubOneDiv FieldInterpretation.real
  simpa using tendsto_slope_zero_of_hasDerivAt (Real.hasDerivAt_exp 0)

theorem limitExpSubOneDiv_complex : limitExpSubOneDiv.Holds .complex := by
  limit_intro limitExpSubOneDiv FieldInterpretation.complex
  simpa using tendsto_slope_zero_of_hasDerivAt (Complex.hasDerivAt_exp 0)

theorem limitLogOneAddDiv_real : limitLogOneAddDiv.Holds .real := by
  limit_intro limitLogOneAddDiv FieldInterpretation.real
  have h : HasDerivAt (fun v : ℝ => Real.log (1 + v)) 1 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using this
  simpa using tendsto_slope_zero_of_hasDerivAt h

theorem limitOneSubCosDivSq_real : limitOneSubCosDivSq.Holds .real := by
  limit_intro limitOneSubCosDivSq FieldInterpretation.real
  have h1 : Tendsto (fun v : ℝ => Real.sin v / v) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_slope_zero_of_hasDerivAt (Real.hasDerivAt_sin 0)
  have h2 : Tendsto (fun v : ℝ => v / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simpa using hv
  have h3 := ((h1.comp h2).pow 2).const_mul (1 / 2 : ℝ)
  simp only [one_pow, mul_one] at h3
  refine ⟨by norm_num, h3.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv : v ≠ 0 := hv
  have hc : Real.cos v = 1 - 2 * Real.sin (v / 2) ^ 2 := by
    have h := Real.cos_two_mul (v / 2)
    have h' := Real.sin_sq_add_cos_sq (v / 2)
    rw [show 2 * (v / 2) = v by ring] at h
    linarith
  simp only [Function.comp, hc]
  field_simp
  ring

theorem limitLogOneAddDiv_complex : limitLogOneAddDiv.Holds .complex := by
  limit_intro limitLogOneAddDiv FieldInterpretation.complex
  have h : HasDerivAt (fun v : ℂ => Complex.log (1 + v)) 1 0 := by
    have := ((hasDerivAt_id' (0 : ℂ)).const_add 1).clog (by simp)
    simpa using this
  simpa using tendsto_slope_zero_of_hasDerivAt h

theorem limitOneSubCosDivSq_complex : limitOneSubCosDivSq.Holds .complex := by
  limit_intro limitOneSubCosDivSq FieldInterpretation.complex
  have h1 : Tendsto (fun v : ℂ => Complex.sin v / v) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_slope_zero_of_hasDerivAt (Complex.hasDerivAt_sin 0)
  have h2 : Tendsto (fun v : ℂ => v / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_id.div_const (2 : ℂ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simpa using hv
  have h3 := ((h1.comp h2).pow 2).const_mul (1 / 2 : ℂ)
  simp only [one_pow, mul_one] at h3
  refine ⟨by norm_num, h3.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv : v ≠ 0 := hv
  have hc : Complex.cos v = 1 - 2 * Complex.sin (v / 2) ^ 2 := by
    have h := Complex.cos_two_mul (v / 2)
    have h' := Complex.sin_sq_add_cos_sq (v / 2)
    rw [show 2 * (v / 2) = v by ring] at h
    linear_combination h + 2 * h'
  simp only [Function.comp, hc]
  field_simp
  ring


/-! ### Hyperbolic, reciprocal and inverse functions -/

private theorem ne_of_eventually_le {t c : ℝ} (h : ∀ᶠ v in 𝓝 t, v ≤ c) : t ≠ c := by
  rintro rfl
  obtain ⟨v, hv, hlt⟩ := (h.and_frequently (frequently_gt_nhds t)).exists
  linarith

private theorem ne_of_eventually_ge {t c : ℝ} (h : ∀ᶠ v in 𝓝 t, c ≤ v) : t ≠ c := by
  rintro rfl
  obtain ⟨v, hv, hlt⟩ := (h.and_frequently (frequently_lt_nhds t)).exists
  linarith

theorem derivSinh_real : derivSinh.Holds .real := by
  deriv_intro derivSinh FieldInterpretation.real
  exact Real.hasDerivAt_sinh t

theorem derivSinh_complex : derivSinh.Holds .complex := by
  deriv_intro derivSinh FieldInterpretation.complex
  exact Complex.hasDerivAt_sinh t

theorem derivCosh_real : derivCosh.Holds .real := by
  deriv_intro derivCosh FieldInterpretation.real
  exact Real.hasDerivAt_cosh t

theorem derivCosh_complex : derivCosh.Holds .complex := by
  deriv_intro derivCosh FieldInterpretation.complex
  exact Complex.hasDerivAt_cosh t

theorem derivTanh_real : derivTanh.Holds .real := by
  deriv_intro derivTanh FieldInterpretation.real
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  refine ⟨pow_ne_zero 2 hc, ?_⟩
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
  have hf : Real.sinh / Real.cosh = Real.tanh := by
    funext v; simp [Real.tanh_eq_sinh_div_cosh]
  rw [hf] at h
  refine h.congr_deriv ?_
  have := Real.cosh_sq_sub_sinh_sq t
  field_simp
  linear_combination this

theorem derivArcsin_real : derivArcsin.Holds .real := by
  deriv_intro derivArcsin FieldInterpretation.real
  have h1 : t ≠ 1 := ne_of_eventually_le (hF.mono fun v h => h.2)
  have h2 : t ≠ -1 := ne_of_eventually_ge (hF.mono fun v h => h.1)
  have hle := hF.self_of_nhds
  have hpos : 0 < 1 - t ^ 2 := by
    have : t < 1 := lt_of_le_of_ne hle.2 h1
    have : -1 < t := lt_of_le_of_ne hle.1 (Ne.symm h2)
    nlinarith
  refine ⟨⟨hpos.le, (Real.sqrt_pos.2 hpos).ne'⟩, ?_⟩
  exact Real.hasDerivAt_arcsin h2 h1

theorem derivArccos_real : derivArccos.Holds .real := by
  deriv_intro derivArccos FieldInterpretation.real
  have h1 : t ≠ 1 := ne_of_eventually_le (hF.mono fun v h => h.2)
  have h2 : t ≠ -1 := ne_of_eventually_ge (hF.mono fun v h => h.1)
  have hle := hF.self_of_nhds
  have hpos : 0 < 1 - t ^ 2 := by
    have : t < 1 := lt_of_le_of_ne hle.2 h1
    have : -1 < t := lt_of_le_of_ne hle.1 (Ne.symm h2)
    nlinarith
  refine ⟨⟨hpos.le, (Real.sqrt_pos.2 hpos).ne'⟩, ?_⟩
  exact (Real.hasDerivAt_arccos h2 h1).congr_deriv (by ring)

theorem derivCot_real : derivCot.Holds .real := by
  deriv_intro derivCot FieldInterpretation.real
  have hs : Real.sin t ≠ 0 := hF.self_of_nhds
  refine ⟨pow_ne_zero 2 hs, ?_⟩
  have h := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs
  have hf : Real.cos / Real.sin = Real.cot := by
    funext v; simp [Real.cot_eq_cos_div_sin]
  rw [hf] at h
  refine h.congr_deriv ?_
  have := Real.sin_sq_add_cos_sq t
  field_simp
  linear_combination -this

theorem derivCot_complex : derivCot.Holds .complex := by
  deriv_intro derivCot FieldInterpretation.complex
  have hs : Complex.sin t ≠ 0 := hF.self_of_nhds
  refine ⟨pow_ne_zero 2 hs, ?_⟩
  have h := (Complex.hasDerivAt_cos t).div (Complex.hasDerivAt_sin t) hs
  have hf : Complex.cos / Complex.sin = Complex.cot := by
    funext v; simp [Complex.cot_eq_cos_div_sin]
  rw [hf] at h
  refine h.congr_deriv ?_
  have := Complex.sin_sq_add_cos_sq t
  field_simp
  linear_combination -this

theorem derivTanh_complex : derivTanh.Holds .complex := by
  deriv_intro derivTanh FieldInterpretation.complex
  have hc : Complex.cosh t ≠ 0 := hF.self_of_nhds
  refine ⟨pow_ne_zero 2 hc, ?_⟩
  have h := (Complex.hasDerivAt_sinh t).div (Complex.hasDerivAt_cosh t) hc
  have hf : Complex.sinh / Complex.cosh = Complex.tanh := by
    funext v; simp [Complex.tanh_eq_sinh_div_cosh]
  rw [hf] at h
  refine h.congr_deriv ?_
  have := Complex.cosh_sq_sub_sinh_sq t
  field_simp
  linear_combination this

theorem derivArctanh_real : derivArctanh.Holds .real := by
  deriv_intro derivArctanh FieldInterpretation.real
  have ht := hF.self_of_nhds
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨hpos.ne', ?_⟩
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  -- `artanh v = 1/2 * log ((1 + v) / (1 - v))` near `t`.
  have heq : (fun v => 1 / 2 * Real.log ((1 + v) / (1 - v))) =ᶠ[𝓝 t] Real.artanh := by
    filter_upwards [hF] with v hv
    exact (Real.artanh_eq_half_log ⟨hv.1.le, hv.2.le⟩).symm
  have hg : HasDerivAt (fun v : ℝ => (1 + v) / (1 - v)) (2 / (1 - t) ^ 2) t := by
    have h0 := ((hasDerivAt_id' t).const_add 1).div ((hasDerivAt_id' t).const_sub 1) h2.ne'
    have hfun : ((fun x : ℝ => 1 + x) / fun x => 1 - x) = fun v => (1 + v) / (1 - v) := by
      funext v; rfl
    rw [hfun] at h0
    exact h0.congr_deriv (by ring)
  have hlog := (hg.log (div_pos h1 h2).ne').const_mul (1 / 2 : ℝ)
  refine (hlog.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  field_simp
  ring

/-- `1/f` has derivative `-f'/f²`. -/
private theorem hasDerivAt_one_div {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) (hf : f t ≠ 0) :
    HasDerivAt (fun v => 1 / f v) (-f' / f t ^ 2) t := by
  have := (hasDerivAt_const t (1 : ℝ)).div h hf
  exact this.congr_deriv (by ring)

theorem derivSec_real : derivSec.Holds .real := by
  deriv_intro derivSec FieldInterpretation.real
  have hc : Real.cos t ≠ 0 := hF.self_of_nhds
  refine ⟨⟨hc, hc⟩, ?_⟩
  have h := hasDerivAt_one_div (Real.hasDerivAt_cos t) hc
  refine h.congr_deriv ?_
  simp only [RealFunctions.sec, Real.tan_eq_sin_div_cos]
  field_simp

theorem derivCsc_real : derivCsc.Holds .real := by
  deriv_intro derivCsc FieldInterpretation.real
  have hs : Real.sin t ≠ 0 := hF.self_of_nhds
  refine ⟨⟨hs, hs⟩, ?_⟩
  have h := hasDerivAt_one_div (Real.hasDerivAt_sin t) hs
  refine h.congr_deriv ?_
  simp only [RealFunctions.csc, Real.cot_eq_cos_div_sin]
  field_simp

theorem derivCoth_real : derivCoth.Holds .real := by
  deriv_intro derivCoth FieldInterpretation.real
  have hs : Real.sinh t ≠ 0 := hF.self_of_nhds
  refine ⟨pow_ne_zero 2 hs, ?_⟩
  have h := (Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) hs
  have hf : Real.cosh / Real.sinh = RealFunctions.coth := by
    funext v; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh]
  rw [hf] at h
  refine h.congr_deriv ?_
  have := Real.cosh_sq_sub_sinh_sq t
  field_simp
  linear_combination -this

theorem derivSech_real : derivSech.Holds .real := by
  deriv_intro derivSech FieldInterpretation.real
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h := hasDerivAt_one_div (Real.hasDerivAt_cosh t) hc
  refine h.congr_deriv ?_
  simp only [RealFunctions.sech, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem derivCsch_real : derivCsch.Holds .real := by
  deriv_intro derivCsch FieldInterpretation.real
  have hs : Real.sinh t ≠ 0 := hF.self_of_nhds
  refine ⟨⟨hs, hs⟩, ?_⟩
  have h := hasDerivAt_one_div (Real.hasDerivAt_sinh t) hs
  refine h.congr_deriv ?_
  simp only [RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem derivArcsinh_real : derivArcsinh.Holds .real := by
  deriv_intro derivArcsinh FieldInterpretation.real
  have hpos : 0 < 1 + t ^ 2 := by positivity
  refine ⟨⟨hpos.le, (Real.sqrt_pos.2 hpos).ne'⟩, ?_⟩
  exact (Real.hasDerivAt_arsinh t).congr_deriv (inv_eq_one_div _)

theorem derivArccosh_real : derivArccosh.Holds .real := by
  deriv_intro derivArccosh FieldInterpretation.real
  have h1 : 1 < t := lt_of_le_of_ne hF.self_of_nhds (Ne.symm (ne_of_eventually_ge hF))
  have hpos : 0 < t ^ 2 - 1 := by nlinarith
  refine ⟨⟨hpos.le, (Real.sqrt_pos.2 hpos).ne'⟩, ?_⟩
  exact (Real.hasDerivAt_arcosh h1).congr_deriv (inv_eq_one_div _)


/-! ### Rules with independent metavariables -/

theorem limitConst_real : limitConst.Holds .real := by
  simp only [CalculusRule.Holds, limitConst, LimitHolds]
  intro env _
  simp only [Defined, eval, Function.update_apply, show ("c" : String) ≠ "x" by decide, ite_false]
  exact ⟨trivial, tendsto_const_nhds⟩

theorem limitConst_complex : limitConst.Holds .complex := by
  simp only [CalculusRule.Holds, limitConst, LimitHolds]
  intro env _
  simp only [Defined, eval, Function.update_apply, show ("c" : String) ≠ "x" by decide, ite_false]
  exact ⟨trivial, tendsto_const_nhds⟩

theorem derivConst_real : derivConst.Holds .real := by
  simp only [CalculusRule.Holds, derivConst, DerivativeHoldsUnderConditions]
  intro env _ t _
  simp only [Defined, eval, Function.update_apply, show ("c" : String) ≠ "x" by decide, ite_false,
    Int.cast_zero]
  exact ⟨trivial, hasDerivAt_const t _⟩

theorem derivConst_complex : derivConst.Holds .complex := by
  simp only [CalculusRule.Holds, derivConst, DerivativeHoldsUnderConditions]
  intro env _ t _
  simp only [Defined, eval, Function.update_apply, show ("c" : String) ≠ "x" by decide, ite_false,
    Int.cast_zero]
  exact ⟨trivial, hasDerivAt_const t _⟩

theorem derivPowNonzero_real : derivPowNonzero.Holds .real := by
  simp only [CalculusRule.Holds, derivPowNonzero, DerivativeHoldsUnderConditions]
  intro env hc t hF
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Condition.Holds, Defined, eval,
    FieldInterpretation.real] at hc
  have hF0 := hF.self_of_nhds
  simp only [Defined, eval, FieldInterpretation.real, Function.update_apply, show ("n" : String) ≠ "x" by decide,
    ite_false, ite_true] at hF0 ⊢
  obtain ⟨-, -, k, hk, hkt⟩ := hF0
  obtain ⟨-, -, hn⟩ := hc
  have hnk : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have hk0 : k ≠ 0 := by
    rintro rfl; apply hn; simp [hnk]
  have hk1 : intValue? (env "n" + ((-1 : ℤ) : ℝ)) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnk]; push_cast; ring)
  refine ⟨⟨trivial, trivial, ⟨trivial, trivial⟩, k - 1, hk1, fun h => hkt (by omega)⟩, ?_⟩
  simp only [hk, hk1]
  rw [hnk]
  exact hasDerivAt_zpow k t (by
    by_cases h0 : 0 ≤ k
    · exact Or.inr h0
    · exact Or.inl (hkt (by omega)))

theorem derivPowNonzero_complex : derivPowNonzero.Holds .complex := by
  simp only [CalculusRule.Holds, derivPowNonzero, DerivativeHoldsUnderConditions]
  intro env hc t hF
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Condition.Holds, Defined, eval,
    FieldInterpretation.complex] at hc
  have hF0 := hF.self_of_nhds
  simp only [Defined, eval, FieldInterpretation.complex, Function.update_apply, show ("n" : String) ≠ "x" by decide,
    ite_false, ite_true] at hF0 ⊢
  obtain ⟨-, -, k, hk, hkt⟩ := hF0
  obtain ⟨-, -, hn⟩ := hc
  have hnk : env "n" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk
  have hk0 : k ≠ 0 := by
    rintro rfl; apply hn; simp [hnk]
  have hk1 : intValue? (env "n" + ((-1 : ℤ) : ℂ)) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnk]; push_cast; ring)
  refine ⟨⟨trivial, trivial, ⟨trivial, trivial⟩, k - 1, hk1, fun h => hkt (by omega)⟩, ?_⟩
  simp only [hk, hk1]
  rw [hnk]
  exact hasDerivAt_zpow k t (by
    by_cases h0 : 0 ≤ k
    · exact Or.inr h0
    · exact Or.inl (hkt (by omega)))

/-- **Counterexample.**  The v0.1 power rule is false at `n = 0`, `variableX = 0`:
`variableX^0` is defined around `0`, but `0 · x^(-1)` is undefined at `0`. -/
theorem derivPow_counterexample : ¬ derivPow.Holds .real := by
  simp only [CalculusRule.Holds, derivPow, DerivativeHoldsUnderConditions]
  intro h
  have hdef : ∀ v : ℝ, Defined FieldInterpretation.real (Function.update (fun _ => (0 : ℝ)) "x" v)
      (.pow variableX (.var "n")) := by
    intro v
    simp only [Defined, eval, FieldInterpretation.real, Function.update_apply,
      show ("n" : String) ≠ "x" by decide, ite_false]
    exact ⟨trivial, trivial, 0, by simpa using intValue?_intCast (α := ℝ) 0, by omega⟩
  obtain ⟨hG, -⟩ := h (fun _ => 0) (by simp) 0 (Filter.Eventually.of_forall hdef)
  simp only [Defined, eval, FieldInterpretation.real, Function.update_apply,
    show ("n" : String) ≠ "x" by decide, ite_false, ite_true] at hG
  obtain ⟨-, -, -, k, hk, hne⟩ := hG
  have hk' : k = -1 := by
    have := (intValue?_eq_some_iff _ _).1 hk
    push_cast at this
    exact_mod_cast this.symm
  exact hne (by omega) rfl

/-! ## Catalogue -/

def lnComplexFinding : String :=
  "complex: not proved; ln is defined for z ≠ 0 but the principal logarithm is not differentiable on the negative real axis (its branch cut), so the statement fails there."

def arctanComplexFinding : String :=
  "complex: not proved here."

/-- The Calculus catalogue (limits, then derivatives, in v0.1 load order). -/
def calculusRuleCatalog : List CalculusCatalogEntry := [
  { rule := limitConst, ruleDecl := ``limitConst,
    proofs := [(.real, ``limitConst_real), (.complex, ``limitConst_complex)] },
  { rule := derivConst, ruleDecl := ``derivConst,
    proofs := [(.real, ``derivConst_real), (.complex, ``derivConst_complex)] },
  { rule := derivPow, ruleDecl := ``derivPow, proofs := [], unproved := [.complex],
    counterexamples := [(.real, ``derivPow_counterexample)],
    findings := ["counterexample: at n = 0 and x = 0, x^0 is defined around 0 but n * x^(n - 1) = 0 * x^(-1) is undefined at 0, so the v0.1 rule, whose only condition is FreeQ, fails there (Lean theorem derivPow_counterexample). The strengthened variant calculus.derivative.power_nonzero, with the condition n ≠ 0, is proved."] },
  { rule := derivPowNonzero, ruleDecl := ``derivPowNonzero,
    proofs := [(.real, ``derivPowNonzero_real), (.complex, ``derivPowNonzero_complex)],
    findings := ["strengthened: the condition n ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not the v0.1 rule as stated: it excludes the degenerate case of the counterexample to calculus.derivative.power, which stays refuted."] },
  { rule := limitSinDiv, ruleDecl := ``limitSinDiv,
    proofs := [(.real, ``limitSinDiv_real), (.complex, ``limitSinDiv_complex)] },
  { rule := limitTanDiv, ruleDecl := ``limitTanDiv,
    proofs := [(.real, ``limitTanDiv_real), (.complex, ``limitTanDiv_complex)] },
  { rule := limitOneSubCosDivSq, ruleDecl := ``limitOneSubCosDivSq,
    proofs := [(.real, ``limitOneSubCosDivSq_real), (.complex, ``limitOneSubCosDivSq_complex)] },
  { rule := limitExpSubOneDiv, ruleDecl := ``limitExpSubOneDiv,
    proofs := [(.real, ``limitExpSubOneDiv_real), (.complex, ``limitExpSubOneDiv_complex)] },
  { rule := limitLogOneAddDiv, ruleDecl := ``limitLogOneAddDiv,
    proofs := [(.real, ``limitLogOneAddDiv_real), (.complex, ``limitLogOneAddDiv_complex)] },
  { rule := derivId, ruleDecl := ``derivId,
    proofs := [(.real, ``derivId_real), (.complex, ``derivId_complex)] },
  { rule := derivSin, ruleDecl := ``derivSin,
    proofs := [(.real, ``derivSin_real), (.complex, ``derivSin_complex)] },
  { rule := derivCos, ruleDecl := ``derivCos,
    proofs := [(.real, ``derivCos_real), (.complex, ``derivCos_complex)] },
  { rule := derivExp, ruleDecl := ``derivExp,
    proofs := [(.real, ``derivExp_real), (.complex, ``derivExp_complex)] },
  { rule := derivLn, ruleDecl := ``derivLn,
    proofs := [(.real, ``derivLn_real)], unproved := [.complex], findings := [lnComplexFinding] },
  { rule := derivTan, ruleDecl := ``derivTan,
    proofs := [(.real, ``derivTan_real), (.complex, ``derivTan_complex)] },
  { rule := derivArctan, ruleDecl := ``derivArctan,
    proofs := [(.real, ``derivArctan_real)], unproved := [.complex],
    findings := [arctanComplexFinding] },
  { rule := derivSinh, ruleDecl := ``derivSinh,
    proofs := [(.real, ``derivSinh_real), (.complex, ``derivSinh_complex)] },
  { rule := derivCosh, ruleDecl := ``derivCosh,
    proofs := [(.real, ``derivCosh_real), (.complex, ``derivCosh_complex)] },
  { rule := derivTanh, ruleDecl := ``derivTanh,
    proofs := [(.real, ``derivTanh_real), (.complex, ``derivTanh_complex)] },
  { rule := derivArctanh, ruleDecl := ``derivArctanh, proofs := [(.real, ``derivArctanh_real)],
    findings := ["real: Mathlib has no derivative lemma for Real.artanh at this revision; the proof derives it from artanh x = 1/2 log((1 + x)/(1 - x)) on (-1, 1)."] },
  { rule := derivArcsin, ruleDecl := ``derivArcsin, proofs := [(.real, ``derivArcsin_real)] },
  { rule := derivArccos, ruleDecl := ``derivArccos, proofs := [(.real, ``derivArccos_real)] },
  { rule := derivCot, ruleDecl := ``derivCot,
    proofs := [(.real, ``derivCot_real), (.complex, ``derivCot_complex)] },
  { rule := derivSec, ruleDecl := ``derivSec, proofs := [(.real, ``derivSec_real)] },
  { rule := derivCsc, ruleDecl := ``derivCsc, proofs := [(.real, ``derivCsc_real)] },
  { rule := derivCoth, ruleDecl := ``derivCoth, proofs := [(.real, ``derivCoth_real)] },
  { rule := derivSech, ruleDecl := ``derivSech, proofs := [(.real, ``derivSech_real)] },
  { rule := derivCsch, ruleDecl := ``derivCsch, proofs := [(.real, ``derivCsch_real)] },
  { rule := derivArcsinh, ruleDecl := ``derivArcsinh, proofs := [(.real, ``derivArcsinh_real)] },
  { rule := derivArccosh, ruleDecl := ``derivArccosh, proofs := [(.real, ``derivArccosh_real)] }
]

/-- Every catalogue rule is well formed. -/
theorem calculusRuleCatalog_wellFormed : ∀ e ∈ calculusRuleCatalog, e.rule.wellFormed = true := by
  intro e he
  simp only [calculusRuleCatalog, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Calculus
