module

public import OSR.Heads.Gamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter02.Section02_03.StatedRules014To099
public import OSR.Toolkit.VariantCoverage
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.HypergeometricIntegrals
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PolynomialSums
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The published rule has no scalar tests beyond independence. -/
def rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule099ExpOfLinearPowerClosedForm with
    id := rubi02_03Rule099ExpOfLinearPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
    conditions := []
    offCutComplex := [] }

def rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi02_03Rule099ExpOfLinearPowerClosedForm.heads

/-- At `F=1`, `m=2` and every other scalar one, the source exists near zero, but the written gamma argument is zero at shape 1/2. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have g := hE Heads.incompleteGamma (by simp
    [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads, rubi02_03Rule099ExpOfLinearPowerClosedForm.heads]) _ rfl
  have gd (a x : ℝ) : E.headDefined ⟨"rubi1", "Gamma"⟩ [a, x] ↔ x ∈ realIncompleteGammaDomain a := (g [a, x]).2
  let env (s : String) : ℝ := if s = "m" then 2 else 1
  have H := h.2 E hE
  change rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.HoldsOnDomain _ _ _ _
    rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.body at H
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted)
    rfl env (0 : ℝ) ?_ ?_ ?_ H
  · simp [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted]
  · have hpos : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℝ) + 0))
    filter_upwards [hpos] with v hv
    norm_num [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted, rubi02_03Rule099ExpOfLinearPowerClosedForm,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      PowerExtension.real, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Function.update, env, hv]
  · have hn (j : ℕ) : (2 : ℝ)⁻¹ ≠ (j : ℝ) + 1 := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      norm_num
      linarith
    norm_num [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted, rubi02_03Rule099ExpOfLinearPowerClosedForm,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      PowerExtension.real, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Function.update, env, gd, realIncompleteGammaDomain, hn]

def stationaryComplexGammaSample (s : String) : ℂ :=
  if s = "b" then 0 else if s = "m" then 2 else 1

local macro "read_stationary_gamma_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted,
    rubi02_03Rule099ExpOfLinearPowerClosedForm, stationaryComplexGammaSample,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex,
    Function.update, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.args, Expr.closed, Expr.variesWith, Expr.varList, intValue?_eq_some_iff,
    Complex.cpow_two, Complex.cpow_one, Complex.cpow_neg_one, Complex.mem_slitPlane_iff,
    incompleteGammaDomain])

/-- With `b=0`, `F=1`, `m=2`, and all other parameters one, the source is
constant on the entire complex plane. Shape `1/2` has no registered upper
gamma value at the written zero argument. Independently, the outside
reciprocal has zero base because `b=0`; this is not an isolated cut issue. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex _ h.1
  have g := hE Heads.incompleteGamma (by simp
    [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads, rubi02_03Rule099ExpOfLinearPowerClosedForm.heads]) _ rfl
  have gd (a x : ℂ) : E.headDefined ⟨"rubi1", "Gamma"⟩ [a, x] ↔ x ∈ incompleteGammaDomain a := (g [a, x]).2
  let r := rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted
  have H := (h.2 E hE).2.2
  change r.HoldsOnDomain _ _ _ _ r.body at H
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl stationaryComplexGammaSample (0 : ℂ)
    ?_ ?_ ?_ H
  · simp [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted]
  · exact Eventually.of_forall fun v => by read_stationary_gamma_complex [r]
  · read_stationary_gamma_complex [r, gd]

/-- The additional real argument restriction is not just a stationary-case
artifact. For `F=e`, `m=-1`, and all other parameters one, the source is
regular near zero. At zero both the gamma shape and argument are `-1`,
and the argument stays negative nearby, so the result has no real value
on a neighborhood, not just at a point. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted_not_holds_real_at_negative_gamma_argument :
    ¬ rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real _ h.1
  have g := hE Heads.incompleteGamma (by simp
    [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads, rubi02_03Rule099ExpOfLinearPowerClosedForm.heads]) _ rfl
  have gd (a x : ℝ) : E.headDefined ⟨"rubi1", "Gamma"⟩ [a, x] ↔ x ∈ realIncompleteGammaDomain a := (g [a, x]).2
  let env (s : String) : ℝ := if s = "F" then Real.exp 1 else if s = "m" then -1 else 1
  let r := rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted
  have H := h.2 E hE
  change r.HoldsOnDomain _ _ _ _ r.body at H
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℝ) ?_ ?_ ?_ H
  · simp [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted]
  · have hpos : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℝ) + 0))
    filter_upwards [hpos] with v hv
    norm_num [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted, rubi02_03Rule099ExpOfLinearPowerClosedForm,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      PowerExtension.real, DefinedWithPowers, evalWithPowers, Function.update, env, hv, Real.exp_pos]
  · have hn (j : ℕ) : (-1 : ℝ) ≠ (j : ℝ) + 1 := by
      intro he
      linarith [Nat.cast_nonneg (α := ℝ) j]
    norm_num [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted, rubi02_03Rule099ExpOfLinearPowerClosedForm,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      PowerExtension.real, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Function.update, env, gd, realIncompleteGammaDomain, hn]

abbrev nestedGamma := rubi02_03Rule099ExpOfLinearPowerClosedForm
def stationaryGammaZero (v : String) : Condition := .eq (.var v) (.int 0)
def nestedGammaStationaryCondition : Condition :=
  .or (stationaryGammaZero "b") (.or (stationaryGammaZero "d") (.or (stationaryGammaZero "n")
    (.or (stationaryGammaZero "m") (.eq (.var "F") (.int 1)))))

/-- The factors which force a zero divisor in the printed gamma expression
also make the original source constant. Multiply that source by `x`,
without giving the exponent a value at any formerly excluded point. -/
def rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue : CalculusRule :=
  { nestedGamma with
    id := nestedGamma.id ++ "AtStationaryValue"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
    offCutComplex := []
    result := .app2 .mul (.var "x") nestedGamma.body
    conditions := [nestedGammaStationaryCondition] }

private theorem nested_gamma_stationary_constant {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PowerDerivativeLaws I P)
    (hunit : ∀ p, P.pow 1 p = 1) (env : String → K)
    (hs : env "b" = 0 ∨ env "d" = 0 ∨ env "n" = 0 ∨ env "m" = 0 ∨ env "F" = 1) (x t : K) :
    evalWithPowers I P (Function.update env "x" x) nestedGamma.body =
      evalWithPowers I P (Function.update env "x" t) nestedGamma.body := by
  have hp (p : K) : P.pow p 0 = 1 := by simpa using L.pow_int p 0
  rcases hs with hb | hd | hn | hm | hF <;>
    simp [nestedGamma, rubi02_03Rule099ExpOfLinearPowerClosedForm, evalWithPowers, Function.update,
      hp, hunit, *]

theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue_holds_real :
    rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue.HoldsForAllExponents .real := by
  change rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue.HoldsOnDomain
    FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) _
  apply holds_constant_body_primitive rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    apply nested_gamma_stationary_constant PowerDerivativeLaws.real Real.one_rpow env _ v t
    simpa [nestedGammaStationaryCondition, stationaryGammaZero, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      hc _ (List.mem_singleton_self _)
  · intro env v
    simp only [rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue, nestedGamma,
      rubi02_03Rule099ExpOfLinearPowerClosedForm, evalWithPowers, Function.update_self]

theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue_holds_complex :
    rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue.HoldsForAllExponents .complex := by
  change rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue.HoldsOnDomain
    FieldInterpretation.complex PowerExtension.complex
    (HasValueOffCuts _ _ PrincipalDomain.complex rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue.varyingVariables)
    (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) _
  apply holds_constant_body_primitive rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    apply nested_gamma_stationary_constant PowerDerivativeLaws.complex Complex.one_cpow env _ v t
    simpa [nestedGammaStationaryCondition, stationaryGammaZero, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers] using hc _ (List.mem_singleton_self _)
  · intro env v
    simp only [rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue, nestedGamma,
      rubi02_03Rule099ExpOfLinearPowerClosedForm, evalWithPowers, Function.update_self]

abbrev nestedExp := rubi02_03Rule099ExpOfLinearPowerClosedForm
def nestedAffine : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))
def nestedExponent : Expr := .app2 .mul (.var "d")
  (.pow (.app2 .mul (.var "c") (.pow nestedAffine (.var "n"))) (.var "m"))
def nestedShape : Expr := .pow (.app2 .mul (.var "m") (.var "n")) (.int (-1))
def nestedConfluentArgument : Expr := .app2 .mul nestedExponent (.app1 .ln (.var "F"))

/-- The confluent chart uses `₁F₁(κ;κ+1;z)` with `z` equal to the negative
of the written gamma argument. Unlike real upper gamma, it admits both
signs of `z` at every pole-free shape. -/
def rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart : CalculusRule :=
  { nestedExp with
    id := nestedExp.id ++ "OnConfluentChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
    conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0),
      .ne (.var "m") (.int 0), .ne (.var "n") (.int 0),
      .or (.nint nestedShape) (.gt nestedShape (.int 0))]
    offCutComplex := []
    result := .app2 .mul (.app2 .div nestedAffine (.var "b"))
      (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [.int 1, nestedShape,
        .app2 .add nestedShape (.int 1), nestedConfluentArgument])) }

noncomputable def rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart.heads : List HeadSemantics :=
  [Heads.hypergeometricPFQ]

/-- Pull the confluent equation back through any local argument having
logarithmic derivative `r * b / y`. No sign of that argument is used. -/
theorem _root_.OSR.Toolkit.PFQLaws.hasDerivAt_confluent_monomial
    {K : Type} [NontriviallyNormedField K] [CharZero K]
    {F : Multiset K → Multiset K → K → K} {exp : K → K} (L : PFQLaws F exp)
    {y z : K → K} {t b r : K} (hb : b ≠ 0) (hy : y t ≠ 0) (hr : r ≠ 0)
    (hk : ∀ m : ℕ, r⁻¹ ≠ -m) (hy' : HasDerivAt y b t)
    (hz' : HasDerivAt z (r * b * z t / y t) t) :
    HasDerivAt (fun x => y x / b * F {r⁻¹} {r⁻¹ + 1} (z x)) (exp (z t)) t := by
  obtain ⟨D, hD, hODE⟩ := L.step (a := 0) (b := 0) (by simp) hk (z t)
  change HasDerivAt (F {r⁻¹} {r⁻¹ + 1}) D (z t) at hD
  change z t * D + r⁻¹ * F {r⁻¹} {r⁻¹ + 1} (z t) = r⁻¹ * F 0 0 (z t) at hODE
  rw [L.exp] at hODE
  refine ((hy'.div_const b).mul (hD.comp t hz')).congr_deriv ?_
  simp only [Function.comp_apply]
  calc
    _ = r * (z t * D + r⁻¹ * F {r⁻¹} {r⁻¹ + 1} (z t)) := by
      field_simp
      ring
    _ = _ := by rw [hODE, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

private theorem real_one_f_one_head (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real [Heads.hypergeometricPFQ]) (a b z : ℝ) :
    ((FieldInterpretation.real.withHeadInterpretation E).ext.head
      ⟨"rubi1", "HypergeometricPFQ"⟩ [1, a, b, z] = realHypergeometricPFQ {a} {b} z) ∧
    ((FieldInterpretation.real.withHeadInterpretation E).ext.headDefined
      ⟨"rubi1", "HypergeometricPFQ"⟩ [1, a, b, z] ↔ ∀ m : ℕ, b ≠ -m) := by
  have h := hE Heads.hypergeometricPFQ List.mem_cons_self _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometricPFQ] at h
  refine ⟨(h _).1.trans ?_, (h _).2.trans ?_⟩
  · show Heads.evalHypergeometricPFQArguments realHypergeometricPFQ ⌊(1 : ℝ)⌋₊ [a, b, z] = _
    rw [show ⌊(1 : ℝ)⌋₊ = 1 by simp]
    rfl
  · exact (pfq_domain_iff (k := 1) (by simp) (by simp)).trans (by simp)

/-- The registered entire `₁F₁` supplies a real replacement even where the
printed gamma is not real-valued. No gamma-argument or affine-base sign
condition is added. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart_holds_real :
    rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart.HoldsForAllExponentsWithHeads
      rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart.heads,
    Heads.hypergeometricPFQ], fun E hE env hc t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have B := ExponentialBaseLaws.real E
  have hhead (a b z : ℝ) := (real_one_f_one_head E hE a b z).1
  have hdom (a b z : ℝ) := (real_one_f_one_head E hE a b z).2
  simp [rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart, nestedExp,
    rubi02_03Rule099ExpOfLinearPowerClosedForm, nestedShape, nestedAffine, nestedExponent,
    nestedConfluentArgument, Heads.hypergeometricPFQ, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hhead, hdom,
    K.pow_neg_one, -eventually_and] at hc hF ⊢
  generalize env "F" = F, env "d" = d, env "c" = c, env "a" = a, env "b" = b,
    env "n" = n, env "m" = m at *
  obtain ⟨hb, hd, hm, hn, hk⟩ := hc
  have H := hF.self_of_nhds.1
  have hX := Section02_03.isExponentialBase_nested_monomial B K A hb hd hm hn H.1 H.2 (hF.mono fun _ h => h.2)
  have hκ : ∀ j : ℕ, (m * n)⁻¹ ≠ -(j : ℝ) := by
    intro j hj
    rcases hk with ⟨_, hj'⟩ | ⟨_, hp⟩
    · exact hj' (-(j : ℤ)) ((I.toInt?_eq _ _).2 (by simpa [mul_inv, mul_comm m⁻¹ n⁻¹] using hj))
    · have hp' : 0 < (m * n)⁻¹ := by
        change 0 < n⁻¹ * m⁻¹ at hp
        simpa only [mul_inv, mul_comm m⁻¹ n⁻¹] using hp
      rw [hj] at hp'
      linarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have hk' : ∀ j : ℕ, n⁻¹ * m⁻¹ + 1 ≠ -(j : ℝ) :=
      add_one_ne_neg_natCast (by simpa only [mul_inv, mul_comm m⁻¹ n⁻¹] using hκ)
    simp [hb, hm, hn, h.1, hX.1, hk']
  · have hy := hasDerivAt_const_add_const_mul_id a b t
    have hz := ((Section02_03.hasDerivAt_scaled_linear_power_power K H.1 H.2).const_mul d).mul_const (I.ln F)
    have hz' : HasDerivAt (fun v => d * P.pow (c * P.pow (a + b * v) n) m * I.ln F)
        (m * n * b * (d * P.pow (c * P.pow (a + b * t) n) m * I.ln F) / (a + b * t)) t :=
      hz.congr_deriv (by ring)
    have h := realHypergeometricPFQ_interpretationLaws.hasDerivAt_confluent_monomial (t := t) (y := fun v => a + b * v) hb
      (K.ne_zero _ _ H.1) (mul_ne_zero hm hn) hκ hy hz'
    rw [(hX.2 _).2, show I.exp = Real.exp from rfl]
    have heq := congrArg Real.exp (mul_comm (d * P.pow (c * P.pow (a + b * t) n) m) (I.ln F))
    simpa only [mul_inv, mul_comm m⁻¹ n⁻¹] using h.congr_deriv heq

/-- At a fixed negative integral shape, repeated integration by parts
reduces the primitive to the registered real exponential integral and
finitely many exponential rational terms. The recursion is on the shape,
not the integration variable. -/
noncomputable def nestedResonanceEi : ℕ → ℝ → ℝ
  | 0 => Heads.realExpIntegralEi
  | k + 1 => fun z => (nestedResonanceEi k z - Real.exp z / z ^ (k + 1)) / (k + 1 : ℝ)

theorem hasDerivAt_nestedResonanceEi (k : ℕ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (nestedResonanceEi k) (Real.exp z / z ^ (k + 1)) z := by
  induction k with
  | zero => simpa [nestedResonanceEi] using Heads.hasDerivAt_realExpIntegralEi hz
  | succ k ih =>
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      have hp : z ^ (k + 1) ≠ 0 := pow_ne_zero _ hz
      have hquot := (Real.hasDerivAt_exp z).div (hasDerivAt_pow (k + 1) z) hp
      refine ((ih.sub hquot).div_const (k + 1 : ℝ)).congr_deriv ?_
      simp only [Nat.cast_succ, Nat.add_sub_cancel]
      rw [pow_succ z (k + 1)]
      field_simp
      ring

/-- On a nonzero real argument, resonance does not cause a singularity in
the original integration variable. This covers every positive index `k`
at the calculus level, independently of how a static rule encodes it. -/
theorem hasDerivAt_nested_resonance_of_affine (k : ℕ) (hk : k ≠ 0)
    {y z : ℝ → ℝ} {t b : ℝ} (hb : b ≠ 0) (hy : y t ≠ 0) (hz : z t ≠ 0)
    (hy' : HasDerivAt y b t)
    (hz' : HasDerivAt z (-(b * z t) / ((k : ℝ) * y t)) t) :
    HasDerivAt (fun x => -((k : ℝ) * (y x / b) * z x ^ k) * nestedResonanceEi k (z x))
      (Real.exp (z t)) t := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hP : HasDerivAt (fun x => -((k : ℝ) * (y x / b) * z x ^ k)) 0 t := by
    refine ((((hy'.div_const b).const_mul (k : ℝ)).mul
      ((hasDerivAt_pow k (z t)).comp t hz')).neg).congr_deriv ?_
    have hpow : z t ^ k = z t ^ (k - 1) * z t := by
      have hs : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hs, pow_succ]
    simp only [Function.comp_apply, hpow]
    field_simp
    ring
  refine (hP.mul ((hasDerivAt_nestedResonanceEi k hz).comp t hz')).congr_deriv ?_
  rw [pow_succ (z t) k]
  field_simp
  ring

/-- The recursion has a single finite-sum expression. The loop index uses
only integer powers, and both factorials can be evaluated at positive
arguments of the existing one-argument gamma head. -/
theorem nestedResonanceEi_eq_sum (k : ℕ) {z : ℝ} (hz : z ≠ 0) :
    nestedResonanceEi k z = (Heads.realExpIntegralEi z - Real.exp z *
        ∑ i ∈ Finset.range k, (i.factorial : ℝ) / z ^ (i + 1)) / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [nestedResonanceEi]
  | succ k ih =>
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      have hf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hp : z ^ (k + 1) ≠ 0 := pow_ne_zero _ hz
      simp only [nestedResonanceEi]
      rw [ih, Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ]
      field_simp
      ring

/-- Real exponentiation, expressed in the integer-power binder language.
The cosine factor is used only at a negative base. No value is asserted
at zero, or added to the domain of the original integrand. -/
theorem real_rpow_eq_exp_log_abs_sign_mask {u : ℝ} (hu : u ≠ 0) (p : ℝ) :
    u ^ p = Real.exp (Real.log |u| * p) *
      (1 + ((1 - u / |u|) / 2) * (Real.cos (Real.pi * p) - 1)) := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [Real.rpow_def_of_neg h, Real.log_abs, abs_of_neg h]
    rw [show u / -u = -1 by simp [hu], mul_comm Real.pi p]
    ring
  · rw [Real.rpow_def_of_pos h, abs_of_pos h, div_self hu]
    ring

def maskPower (u p : Expr) : Expr :=
  .app2 .mul (.app1 .exp (.app2 .mul (.app1 .ln (.app1 .abs u)) p))
    (.app2 .add (.int 1)
      (.app2 .mul (.app2 .div (.app2 .sub (.int 1) (.app2 .div u (.app1 .abs u))) (.int 2))
        (.app2 .sub (.app1 .cos (.app2 .mul (.const .pi) p)) (.int 1))))

private theorem read_mask_power (E : HeadInterpretation ℝ)
    (env : String → ℝ) (u p : Expr)
    (hu : Defined (FieldInterpretation.real.withHeadInterpretation E) env u)
    (hp : Defined (FieldInterpretation.real.withHeadInterpretation E) env p)
    (h0 : eval (FieldInterpretation.real.withHeadInterpretation E) env u ≠ 0) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    Defined I env (maskPower u p) ∧
      eval I env (maskPower u p) = eval I env u ^ eval I env p := by
  dsimp only
  constructor
  · let I := FieldInterpretation.real.withHeadInterpretation E
    change Defined I env (maskPower u p)
    have ha : I.fn .abs = fun x => |x| := rfl
    have hDa : I.fnDefined .abs = fun _ => True := rfl
    have hDl : I.lnDefined = fun x => 0 < x := rfl
    have hpos : 0 < |eval I env u| := abs_pos.mpr h0
    have hu' : Defined I env u := hu
    have hp' : Defined I env p := hp
    have h0' : eval I env u ≠ 0 := h0
    norm_num [maskPower, Defined, eval, ha, hDa, hDl, hu', hp', hpos, h0']
  · simpa [maskPower, eval, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
      using (real_rpow_eq_exp_log_abs_sign_mask h0 (eval (FieldInterpretation.real.withHeadInterpretation E) env p)).symm

-- `arith1#sum` evaluates its body in v1. Use the masked expression *only*
-- inside its body; elsewhere retain the usual fractional-power argument.
def binderArgument : Expr := .app2 .mul
  (.app2 .mul (.var "d") (maskPower (.app2 .mul (.var "c") (maskPower nestedAffine (.var "n"))) (.var "m")))
  (.app1 .ln (.var "F"))
def resonanceIndex : Expr :=
  .app1 .neg (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1)))
def resonanceSummand (i : String) : Expr :=
  .app2 .div (.head ⟨"hypergeo0", "gamma"⟩ (.args [.app2 .add (.var i) (.int 1)]))
    (.pow binderArgument (.app2 .add (.var i) (.int 1)))
def resonanceSum (i : String) : Expr :=
  .bind ⟨"arith1", "sum"⟩ i (.args [resonanceSummand i])
    (.args [.int 0, .app2 .sub resonanceIndex (.int 1)])

private theorem read_binder_argument (E : HeadInterpretation ℝ) (env : String → ℝ)
    (hy : env "a" + env "b" * env "x" ≠ 0) (hc : env "c" * (env "a" + env "b" * env "x") ^ env "n" ≠ 0)
    (hF : 0 < env "F") :
    let I := FieldInterpretation.real.withHeadInterpretation E
    Defined I env binderArgument ∧
      eval I env binderArgument =
        env "d" * (env "c" * (env "a" + env "b" * env "x") ^ env "n") ^ env "m" * Real.log (env "F") := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  have hn := read_mask_power E env nestedAffine (.var "n") (by simp [nestedAffine, Defined]) (by trivial)
    (show eval I env nestedAffine ≠ 0 from hy)
  let inner := Expr.app2 .mul (.var "c") (maskPower nestedAffine (.var "n"))
  have hinner : eval I env inner = env "c" * (env "a" + env "b" * env "x") ^ env "n" := by
    change env "c" * eval I env (maskPower nestedAffine (.var "n")) = _
    rw [hn.2]
    rfl
  have hD : Defined I env inner := ⟨trivial, hn.1⟩
  have hm := read_mask_power E env inner (.var "m") hD (by trivial) (by rwa [hinner])
  change Defined I env binderArgument ∧ eval I env binderArgument = _
  constructor
  · exact ⟨⟨trivial, hm.1⟩, trivial, hF⟩
  · change env "d" * eval I env (maskPower inner (.var "m")) * Real.log (env "F") = _
    rw [hm.2, hinner]
    rfl

private theorem read_resonance_summand (E : HeadInterpretation ℝ) (env : String → ℝ) (i : String)
    (j : ℕ) (hi : env i = j) {z : ℝ} (hz : z ≠ 0)
    (harg : Defined (FieldInterpretation.real.withHeadInterpretation E) env binderArgument ∧
      eval (FieldInterpretation.real.withHeadInterpretation E) env binderArgument = z)
    (hGamma : E.GivesMeaning Heads.gamma.sym (.point
      (fun xs => match xs with | [s] => Real.Gamma s | _ => 0)
      (fun xs => match xs with | [s] => ∀ n : ℕ, s ≠ -n | _ => False))) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    Defined I env (resonanceSummand i) ∧
      eval I env (resonanceSummand i) = (j.factorial : ℝ) / z ^ (j + 1) := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  have hj : I.toInt? ((j : ℝ) + 1) = some ((j : ℤ) + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; rfl)
  have hdom : ∀ n : ℕ, (j : ℝ) + 1 ≠ -n := by
    intro n hn
    linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n]
  have hG := hGamma [(j : ℝ) + 1]
  change (E.head ⟨"hypergeo0", "gamma"⟩ [(j : ℝ) + 1] = Real.Gamma ((j : ℝ) + 1)) ∧
    (E.headDefined ⟨"hypergeo0", "gamma"⟩ [(j : ℝ) + 1] ↔ ∀ n : ℕ, (j : ℝ) + 1 ≠ -n) at hG
  have hp : z ^ ((j : ℤ) + 1) = z ^ (j + 1) := by
    exact_mod_cast (zpow_natCast z (j + 1))
  change Defined I env binderArgument ∧ eval I env binderArgument = z at harg
  change Defined I env (resonanceSummand i) ∧ eval I env (resonanceSummand i) = _
  have hExt : I.ext = E := rfl
  constructor
  · simp [hExt, resonanceSummand, Defined, DefinedArguments, eval, evalArguments, hi, hG.1, hG.2,
      hdom, Real.Gamma_nat_eq_factorial, harg.1, harg.2, hj, hp, hz, Nat.factorial_ne_zero]
  · simp [hExt, resonanceSummand, eval, evalArguments, hi, hG.1, Real.Gamma_nat_eq_factorial,
      harg.2, hj, hp]

private theorem read_resonance_sum (E : HeadInterpretation ℝ) (env : String → ℝ)
    (k : ℕ) (hk : 0 < k) {z : ℝ}
    (hS : E.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning)
    (hindex : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env resonanceIndex ∧
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env resonanceIndex = k)
    (hbody : ∀ j < k, Defined (FieldInterpretation.real.withHeadInterpretation E)
        (Function.update env "resonanceIndex" (j : ℝ)) (resonanceSummand "resonanceIndex") ∧
      eval (FieldInterpretation.real.withHeadInterpretation E)
        (Function.update env "resonanceIndex" (j : ℝ)) (resonanceSummand "resonanceIndex") =
          (j.factorial : ℝ) / z ^ (j + 1)) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    DefinedWithPowers I P env (resonanceSum "resonanceIndex") ∧
      evalWithPowers I P env (resonanceSum "resonanceIndex") =
        ∑ j ∈ Finset.range k, (j.factorial : ℝ) / z ^ (j + 1) := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let f : PartialFunction ℝ := ⟨fun v => eval I (Function.update env "resonanceIndex" v)
      (resonanceSummand "resonanceIndex"),
    fun v => Defined I (Function.update env "resonanceIndex" v) (resonanceSummand "resonanceIndex")⟩
  have hs := finiteSum_head_eq_sum_range hS (f := f) k
    (show (k : ℝ) - 1 = (k : ℝ) - 1 from rfl) _ hbody
  have hSome : ∃ v, Defined I (Function.update env "resonanceIndex" v) (resonanceSummand "resonanceIndex") :=
    ⟨0, by simpa using (hbody 0 hk).1⟩
  have hExt : I.ext = E := rfl
  let P := PowerExtension.realWithHeads E
  change DefinedWithPowers I P env resonanceIndex ∧ evalWithPowers I P env resonanceIndex = k at hindex
  change DefinedWithPowers I P env (resonanceSum "resonanceIndex") ∧
    evalWithPowers I P env (resonanceSum "resonanceIndex") = _
  refine ⟨?_, ?_⟩
  · simpa [resonanceSum, Heads.finiteSum, DefinedWithPowers, DefinedArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, evalArgumentsWithPowers, evalWithPowers,
      hindex.1, hindex.2, hExt, f] using And.intro hSome hs.1
  · simpa [resonanceSum, Heads.finiteSum, evalWithPowers, evalArgumentsWithPowers, evalBodies,
      hindex.2, hExt, f] using hs.2

/-- A single fixed-size expression for all negative integral shapes.
`finiteSum` and one-argument gamma are existing registered heads. -/
def rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance : CalculusRule :=
  { nestedExp with
    id := nestedExp.id ++ "AtIntegralResonance"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
    conditions := nestedExp.conditions ++ [.int resonanceIndex, .gt resonanceIndex (.int 0)]
    offCutComplex := []
    result := .app2 .mul
      (.app1 .neg (.app2 .mul (.app2 .mul resonanceIndex (.app2 .div nestedAffine (.var "b")))
        (.pow nestedConfluentArgument resonanceIndex)))
      (.app2 .div
        (.app2 .sub (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [nestedConfluentArgument]))
          (.app2 .mul (.app1 .exp nestedConfluentArgument) (resonanceSum "resonanceIndex")))
        (.head ⟨"hypergeo0", "gamma"⟩ (.args [.app2 .add resonanceIndex (.int 1)]))) }

noncomputable def rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.heads : List HeadSemantics :=
  [Heads.expIntegralEi, Heads.gamma, Heads.finiteSum]

/-- For negative integral shape, the registered finite sum gives a real
primitive wherever the original source is defined. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance_holds_real :
    rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.HoldsForAllExponentsWithHeads
      rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.heads,
    Heads.expIntegralEi, Heads.gamma, Heads.finiteSum], fun E hE env hc t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let A := PowerAlgebraLaws.real_with_heads E
  let B := ExponentialBaseLaws.real E
  let r := rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance
  let b := env "b"
  let m := env "m"
  let n := env "n"
  let y (v : ℝ) := env "a" + b * v
  let u (v : ℝ) := env "c" * P.pow (y v) n
  let w (v : ℝ) := env "d" * P.pow (u v) m
  let z (v : ℝ) := w v * I.ln (env "F")
  have hg := hE Heads.gamma (by simp [rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.heads]) _ rfl
  have hs : E.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning :=
    hE Heads.finiteSum (by simp [rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.heads]) _ rfl
  have hsel : b ≠ 0 ∧ env "d" ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧ env "F" ≠ 1 ∧
      ConditionHoldsWithPowers I P env (.int resonanceIndex) ∧
      ConditionHoldsWithPowers I P env (.gt resonanceIndex (.int 0)) := by
    simpa [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance, nestedExp,
      rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, b, m, n] using hc
  obtain ⟨hb, hd, hm, hn, hF₁, ⟨hi, j, hj⟩, hp⟩ := hsel
  let q := evalWithPowers I P env resonanceIndex
  have hq : q = (j : ℝ) := (I.toInt?_eq _ _).1 hj
  have hqpos : 0 < q := by
    have he : I.lt 0 q := by simpa only [evalWithPowers, Int.cast_zero] using hp.2.2
    change 0 < q at he
    exact he
  have hjpos : 0 < j := by exact_mod_cast (hq ▸ hqpos)
  let k := j.toNat
  have hk : 0 < k := by dsimp [k]; omega
  have hqk : q = (k : ℝ) := by
    rw [hq]
    exact_mod_cast (Int.toNat_of_nonneg hjpos.le).symm
  have hmn : m * n = -(k : ℝ)⁻¹ := by
    have hpow : P.pow (env "m" * env "n") (-1) = (env "m" * env "n")⁻¹ := K.pow_neg_one _
    have eq : -((m * n)⁻¹) = (k : ℝ) := by
      simpa only [q, resonanceIndex, evalWithPowers, Int.cast_neg, Int.cast_one, hpow, m, n] using hqk
    simpa only [inv_neg, inv_inv, neg_neg] using congrArg (fun a : ℝ => -a⁻¹) eq
  have hsource : ∀ᶠ v in 𝓝 t, P.powDefined (y v) n ∧ P.powDefined (u v) m ∧ P.powDefined (env "F") (w v) := by
    filter_upwards [hF] with v hv
    simpa [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance, nestedExp,
      rubi02_03Rule099ExpOfLinearPowerClosedForm, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      DefinedWithPowers, evalWithPowers, Function.update, y, u, w, b, m, n, and_assoc] using hv
  have ht := hsource.self_of_nhds
  have hX := Section02_03.isExponentialBase_nested_monomial B K A hb hd hm hn ht.1 ht.2.1
    (hsource.mono fun _ h => h.2.2)
  have hz₀ (v : ℝ) (hv : P.powDefined (u v) m) : z v ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd (A.ne_zero _ _ hv)) (B.ln_ne _ hX.1 hF₁)
  have hread (v : ℝ) (hy : P.powDefined (y v) n) (hu : P.powDefined (u v) m) :
      DefinedWithPowers I P (Function.update env "x" v) r.result ∧
      evalWithPowers I P (Function.update env "x" v) r.result =
        -((k : ℝ) * (y v / b) * z v ^ k) * nestedResonanceEi k (z v) := by
    let e := Function.update env "x" v
    have hindex : DefinedWithPowers I P e resonanceIndex ∧ evalWithPowers I P e resonanceIndex = k := by
      simpa [e, resonanceIndex, DefinedWithPowers, evalWithPowers, Function.update] using
        And.intro hi (show evalWithPowers I P env resonanceIndex = k from hqk)
    have hAffine : DefinedWithPowers I P e nestedAffine ∧ evalWithPowers I P e nestedAffine = y v :=
      ⟨by simp [nestedAffine, DefinedWithPowers], rfl⟩
    have hArgValue : evalWithPowers I P e nestedConfluentArgument = z v := rfl
    have hIlog : I.lnDefined (e "F") := by simpa [e, Function.update] using hX.1
    have hFpos : 0 < env "F" := by
      have hF' := hX.1
      change 0 < env "F" at hF'
      exact hF'
    have harg : DefinedWithPowers I P e nestedConfluentArgument ∧ evalWithPowers I P e nestedConfluentArgument = z v := by
      refine ⟨?_, hArgValue⟩
      simp only [nestedConfluentArgument, nestedExponent, DefinedWithPowers, evalWithPowers, Expr.closed,
        Bool.false_eq_true, false_and, false_or, true_and, and_true, hAffine.1, hAffine.2, hIlog]
      simpa [u, n, m, e, Function.update] using And.intro hy hu
    have hbody (i : ℕ) (_ : i < k) := read_resonance_summand E
      (Function.update e "resonanceIndex" (i : ℝ)) "resonanceIndex" i (by simp) (hz₀ v hu)
      (by
        apply read_binder_argument
        · simpa [e, y, b, Function.update] using K.ne_zero _ _ hy
        · simpa [e, u, y, b, n, P, PowerExtension.realWithHeads, PowerExtension.real, Function.update]
            using K.ne_zero _ _ hu
        · simpa [e, Function.update] using hFpos) hg
    have hSum := read_resonance_sum E e k hk hs hindex hbody
    change DefinedWithPowers I P e (resonanceSum "resonanceIndex") ∧
      evalWithPowers I P e (resonanceSum "resonanceIndex") = _ at hSum
    have hb' : e "b" = env "b" := rfl
    have hei' := hE Heads.expIntegralEi
      (by simp [rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance.heads]) _ rfl
    have hEi := hei' [z v]
    change (E.head ⟨"rubi1", "ExpIntegralEi"⟩ [z v] = Heads.realExpIntegralEi (z v)) ∧
      (E.headDefined ⟨"rubi1", "ExpIntegralEi"⟩ [z v] ↔ z v ≠ 0) at hEi
    have hExp : I.exp = Real.exp := rfl
    have hΓ := hg [(k : ℝ) + 1]
    change (E.head ⟨"hypergeo0", "gamma"⟩ [(k : ℝ) + 1] = Real.Gamma ((k : ℝ) + 1)) ∧
      (E.headDefined ⟨"hypergeo0", "gamma"⟩ [(k : ℝ) + 1] ↔ ∀ j : ℕ, (k : ℝ) + 1 ≠ -j) at hΓ
    have hΓpos (j : ℕ) : (k : ℝ) + 1 ≠ -j := by
      intro eq
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j]
    have hPdom : P.powDefined (z v) (k : ℝ) := by
      simpa only [Int.cast_natCast] using K.int_defined (z v) (k : ℤ) (hz₀ v hu)
    have hPval : P.pow (z v) (k : ℝ) = z v ^ k := by simpa using K.pow_int (z v) (k : ℤ)
    have hExt : I.ext = E := rfl
    change DefinedWithPowers I P e r.result ∧ evalWithPowers I P e r.result = _
    refine ⟨?_, ?_⟩
    · simp [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance, DefinedWithPowers,
        DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hAffine.1, hb, hb', b, harg.1, harg.2, hindex.1, hindex.2, hEi.2, hz₀ v hu, hSum.1,
        hExt, hΓ.1, hΓ.2, hΓpos, Real.Gamma_nat_eq_factorial, Nat.factorial_ne_zero, hPdom]
    · simp [r, rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance, evalWithPowers,
        evalArgumentsWithPowers, hAffine.2, harg.2, hindex.2, hEi.1, hExt, hExp, hb',
        hSum.2, hΓ.1, Real.Gamma_nat_eq_factorial, hPval, y, b, nestedResonanceEi_eq_sum k (hz₀ v hu)]
  have hz' : HasDerivAt z (-(b * z t) / ((k : ℝ) * y t)) t := by
    have h := ((Section02_03.hasDerivAt_scaled_linear_power_power K ht.1 ht.2.1).const_mul (env "d")).mul_const (I.ln (env "F"))
    refine h.congr_deriv ?_
    rw [hmn]
    simp only [z, w, div_eq_mul_inv, mul_inv]
    ring
  have hmain := hasDerivAt_nested_resonance_of_affine k (Nat.ne_of_gt hk) (t := t) (y := y) (z := z) hb
    (K.ne_zero _ _ ht.1) (hz₀ t ht.2.1) (hasDerivAt_const_add_const_mul_id (env "a") b t) hz'
  refine ⟨hsource.mono (fun v hv => (hread v hv.1 hv.2.1).1), ?_⟩
  have hval : evalWithPowers I P (Function.update env "x" t) r.body = Real.exp (z t) := by
    change P.pow (env "F") (w t) = Real.exp (z t)
    calc
      _ = Real.exp (I.ln (env "F") * w t) := (hX.2 (w t)).2
      _ = _ := congrArg Real.exp (mul_comm _ _)
  change HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) r.result)
    (evalWithPowers I P (Function.update env "x" t) r.body) t
  rw [hval]
  apply hmain.congr_of_eventuallyEq
  exact hsource.mono fun v hv => (hread v hv.1 hv.2.1).2

theorem rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted_covered_by_variants_real :
    rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.CoveredByVariants
      rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads
      [rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue,
       rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart,
       rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance] .real := by
  refine ⟨by simp, by decide, ?_, fun E _ env t ht => ?_⟩
  · have h : AllHeadsHaveMeaning HeadSemantics.real
        rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads := by
      simp [AllHeadsHaveMeaning, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted.heads,
        rubi02_03Rule099ExpOfLinearPowerClosedForm.heads, Heads.incompleteGamma]
    obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real _ h
    refine ⟨E, fun _ => 1, 0, hE, ?_, ?_⟩
    · simp [rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted]
    · have hev : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
        (continuous_const.add continuous_id).continuousAt.eventually
          (lt_mem_nhds (by norm_num : 0 < (1 : ℝ) + 0))
      filter_upwards [hev] with v hv
      norm_num [CoverageReading.real, rubi02_03Rule099ExpOfLinearPowerClosedFormAsPrinted,
        rubi02_03Rule099ExpOfLinearPowerClosedForm, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, PowerExtension.real, Function.update, hv]
  · let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    have K := PowerDerivativeLaws.realWithHeads E
    have hbody := ht.2
    by_cases hstat : env "b" = 0 ∨ env "d" = 0 ∨ env "n" = 0 ∨ env "m" = 0 ∨ env "F" = 1
    · refine ⟨rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue, by simp, ?_, hbody⟩
      simpa [CoverageReading.real, rubi02_03Rule099ExpOfLinearPowerClosedFormAtStationaryValue,
        nestedGammaStationaryCondition, stationaryGammaZero, ConditionHoldsWithPowers,
        DefinedWithPowers, evalWithPowers] using hstat
    push Not at hstat
    obtain ⟨hb, hd, hn, hm, hF⟩ := hstat
    let s := (env "m" * env "n")⁻¹
    have hs₀ : s ≠ 0 := inv_ne_zero (mul_ne_zero hm hn)
    have hsD : DefinedWithPowers I P env nestedShape := by
      simp [nestedShape, DefinedWithPowers, evalWithPowers, hm, hn]
    have hsV : evalWithPowers I P env nestedShape = s := by
      have hp : P.pow (env "m" * env "n") (-1) = s := K.pow_neg_one _
      simpa only [nestedShape, evalWithPowers, Int.cast_neg, Int.cast_one] using hp
    have hqD : DefinedWithPowers I P env resonanceIndex := hsD
    have hqV : evalWithPowers I P env resonanceIndex = -s := congrArg Neg.neg hsV
    have hchart (hh : ¬ (∃ j : ℤ, I.toInt? s = some j) ∨ 0 < s) :
        (CoverageReading.real E).AppliesAt
          rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart env t := by
      refine ⟨?_, hbody⟩
      have hcond : ConditionHoldsWithPowers I P env (.nint nestedShape) ∨
          ConditionHoldsWithPowers I P env (.gt nestedShape (.int 0)) := by
        rcases hh with hh | hh
        · exact Or.inl ⟨hsD, fun ⟨j, hj⟩ => hh ⟨j, hsV ▸ hj⟩⟩
        · right
          refine ⟨hsD, by trivial, ?_⟩
          have hp : I.lt 0 s := hh
          simpa only [evalWithPowers, Int.cast_zero, hsV] using hp
      simpa [CoverageReading.real, rubi02_03Rule099ExpOfLinearPowerClosedFormOnConfluentChart,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hb, hd, hm, hn] using hcond
    by_cases hspos : 0 < s
    · exact ⟨_, by simp, hchart (.inr hspos)⟩
    by_cases hsint : ∃ j : ℤ, I.toInt? s = some j
    · obtain ⟨j, hj⟩ := hsint
      have hjV : s = (j : ℝ) := (I.toInt?_eq _ _).1 hj
      have hqi : I.toInt? (-s) = some (-j) := (I.toInt?_eq _ _).2 (by simp [hjV])
      have hqp : 0 < -s := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hspos) hs₀)
      refine ⟨rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance, by simp, ?_, hbody⟩
      have hqi' : ConditionHoldsWithPowers I P env (.int resonanceIndex) :=
        ⟨hqD, -j, hqV.symm ▸ hqi⟩
      have hqp' : ConditionHoldsWithPowers I P env (.gt resonanceIndex (.int 0)) := by
        refine ⟨hqD, by trivial, ?_⟩
        have hp : I.lt 0 (-s) := hqp
        simpa only [evalWithPowers, Int.cast_zero, hqV] using hp
      simpa [CoverageReading.real, rubi02_03Rule099ExpOfLinearPowerClosedFormAtIntegralResonance,
        rubi02_03Rule099ExpOfLinearPowerClosedForm, nestedExp, ConditionHoldsWithPowers,
        DefinedWithPowers, evalWithPowers, hb, hd, hm, hn, hF] using And.intro hqi' hqp'
    · exact ⟨_, by simp, hchart (.inl hsint)⟩

end OSR.Rubi
