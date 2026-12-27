module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # By parts for an affine power times an inverse tangent of tanh or coth -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace HyperbolicArctanParts

def power : Expr := .pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))
def width : Expr := .app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))
def z : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))
def affine (op : UnaryOperation) : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 op z))
def angle (op : UnaryOperation) (cot : Bool) : Expr := .app1 .arctan (if cot then .pow (affine op) (.int (-1)) else affine op)
def denominator (op : UnaryOperation) (ratio : UnaryOperation) : Expr :=
  .app2 .mul (.pow (.app1 op z) (.int 2)) (.app2 .add (.int 1) (.pow (affine ratio) (.int 2)))
def recurrence (r : CalculusRule) (ratio op : UnaryOperation) (cot : Bool) (sign : ℤ) : CalculusRule :=
  { r with
    conditions := [.ne width (.int 0)]
    result := .app2 .add (.app2 .mul (.app2 .mul power (angle ratio cot)) (.pow width (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int sign) (.app2 .mul (.var "d") (.var "b"))) (.pow width (.int (-1)))) (.var "I1"))
    integrals := [("I1", .app2 .mul power (.pow (denominator op ratio) (.int (-1))))]
    offCutComplex := []
    description := "By parts with the full real inverse tangent derivative" }

end HyperbolicArctanParts

open HyperbolicArctanParts

private theorem arctan_slope {w : ℝ → ℝ} {w' t : ℝ} (h : HasDerivAt w w' t) :
    HasDerivAt (fun x => Real.arctan (w x)) (w' * (1 + w t ^ 2)⁻¹) t := by
  simpa only [div_eq_mul_inv, one_mul, mul_comm, Function.comp_def] using (Real.hasDerivAt_arctan (w t)).comp t h

private theorem arccot_slope {w : ℝ → ℝ} {w' t : ℝ} (h : HasDerivAt w w' t) (hn : w t ≠ 0) :
    HasDerivAt (fun x => Real.arctan (w x)⁻¹) (-(w' * (1 + w t ^ 2)⁻¹)) t := by
  refine (arctan_slope (h.inv hn)).congr_deriv ?_
  change (-w' / w t ^ 2) * (1 + (w t)⁻¹ ^ 2)⁻¹ = -(w' * (1 + w t ^ 2)⁻¹)
  have h1 : 1 + (w t)⁻¹ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + w t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem parts_deriv {A : ℝ → ℝ} {k D e f m t : ℝ}
    (hp : RealPowerIsDefined (e + f * t) m) (hwidth : f * (m + 1) ≠ 0)
    (hA : HasDerivAt A (k * D⁻¹) t) {Φ : ℝ → ℝ}
    (hΦ : HasDerivAt Φ ((e + f * t) ^ (m + 1) * D⁻¹) t) :
    HasDerivAt (fun x => (e + f * x) ^ (m + 1) * A x * (f * (m + 1))⁻¹ +
      (-k * (f * (m + 1))⁻¹) * Φ x) ((e + f * t) ^ m * A t) t := by
  have K := PowerDerivativeLaws.real
  have hL : HasDerivAt (fun x => e + f * x) f t := ((hasDerivAt_id' t).const_mul f).const_add e |>.congr_deriv (mul_one f)
  have hpow := K.defined_of_eq_add_int 1 hp (by push_cast; rfl : m + 1 = m + (↑(1 : ℤ) : ℝ))
  have hD := K.hasDerivAt_comp_div (f := fun x => e + f * x) hpow hL
  change HasDerivAt (fun x => (e + f * x) ^ (m + 1)) _ t at hD
  rw [K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hp) (m + 1) m 1 (by push_cast; rfl)] at hD
  have hd : HasDerivAt (fun x => (e + f * x) ^ (m + 1)) (f * (m + 1) * (e + f * t) ^ m) t := by
    refine hD.congr_deriv ?_
    simp only [PowerExtension.real, pow_one, div_eq_mul_inv]
    field_simp [K.ne_zero _ _ hp]
  refine (((hd.fun_mul hA).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  change (_ + _) * (f * (m + 1))⁻¹ + _ = _
  rw [add_mul]
  have hcancel : f * (m + 1) * (e + f * t) ^ m * A t * (f * (m + 1))⁻¹ = (e + f * t) ^ m * A t := by
    calc
      _ = ((e + f * t) ^ m * A t) * ((f * (m + 1)) * (f * (m + 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hwidth, mul_one]
  rw [hcancel]
  ring

/-- Retain the full derivative instead of requiring a negative real square. -/
def rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative : CalculusRule :=
  { recurrence rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction .tanh .cosh false (-1) with
    id := "integration.rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative" }

def rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative.heads : List HeadSemantics := []

theorem rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative_holds_real :
    rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative.HoldsForAllExponentsWithHeads rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative.heads], fun E _ => ?_⟩
  intro env hc t hF
  simp only [rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative, rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction, recurrence,
    power, width, angle, affine, z, denominator, Bool.false_eq_true, ite_false, ite_true] at hc hF ⊢
  read_rule at hc hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m at *
  have hwidth : f * (m + 1) ≠ 0 := mul_ne_zero hc.1 hc.2
  have hPn := hF.mono fun v hv => PowerDerivativeLaws.real.defined_of_eq_add_int 1 hv
    (by push_cast; rfl : m + 1 = m + (↑(1 : ℤ) : ℝ))
  let w (x : ℝ) := c + d * Real.tanh (a + b * x)
  let D := Real.cosh (a + b * t) ^ 2 * (1 + w t ^ 2)
  have hw := ((hasDerivAt_tanh_linear a b t).const_mul d).const_add c
  have hA := arctan_slope hw
  have hA' : HasDerivAt (fun x => Real.arctan (w x)) ((d * b) * D⁻¹) t := by
    refine hA.congr_deriv ?_
    simp only [D, w, mul_inv_rev, div_eq_mul_inv]
    ring
  have hDn : ∀ x, Real.cosh (a + b * x) ≠ 0 ∧ 1 + w x ^ 2 ≠ 0 :=
    fun x => ⟨(Real.cosh_pos _).ne', by positivity⟩
  refine ⟨⟨hPn, Filter.Eventually.of_forall fun x => Or.inl (hDn x)⟩,
    fun Φ hΦ => ⟨⟨hPn, Or.inl hc⟩, ?_⟩⟩
  simpa only [w, mul_inv_rev, neg_neg, neg_mul] using
    parts_deriv hF.self_of_nhds hwidth hA' (Φ := Φ "I1") (by simpa only [D, w, mul_inv_rev] using hΦ)

/-- Retain the full derivative instead of requiring a negative real square. -/
def rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative : CalculusRule :=
  { recurrence rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction .tanh .cosh true (1) with
    id := "integration.rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative" }

def rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative.heads : List HeadSemantics := []

theorem rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative_holds_real :
    rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative.HoldsForAllExponentsWithHeads rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative.heads], fun E _ => ?_⟩
  intro env hc t hF
  simp only [rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative, rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction, recurrence,
    power, width, angle, affine, z, denominator, Bool.false_eq_true, ite_false, ite_true] at hc hF ⊢
  read_rule at hc hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m at *
  have hwidth : f * (m + 1) ≠ 0 := mul_ne_zero hc.1 hc.2
  have hPn := hF.1.mono fun v hv => PowerDerivativeLaws.real.defined_of_eq_add_int 1 hv
    (by push_cast; rfl : m + 1 = m + (↑(1 : ℤ) : ℝ))
  let w (x : ℝ) := c + d * Real.tanh (a + b * x)
  let D := Real.cosh (a + b * t) ^ 2 * (1 + w t ^ 2)
  have hw := ((hasDerivAt_tanh_linear a b t).const_mul d).const_add c
  have hw0 : w t ≠ 0 := hF.2.self_of_nhds.elim id (fun h => h.elim (fun h => h.ne') And.left)
  have hA := arccot_slope hw hw0
  have hA' : HasDerivAt (fun x => Real.arctan (w x)⁻¹) ((-(d * b)) * D⁻¹) t := by
    refine hA.congr_deriv ?_
    simp only [D, w, mul_inv_rev, div_eq_mul_inv]
    ring
  have hDn : ∀ x, Real.cosh (a + b * x) ≠ 0 ∧ 1 + w x ^ 2 ≠ 0 :=
    fun x => ⟨(Real.cosh_pos _).ne', by positivity⟩
  refine ⟨⟨hPn, Filter.Eventually.of_forall fun x => Or.inl (hDn x)⟩,
    fun Φ hΦ => ⟨⟨⟨hPn, hF.2⟩, Or.inl hc⟩, ?_⟩⟩
  simpa only [w, mul_inv_rev, neg_neg, neg_mul] using
    parts_deriv hF.1.self_of_nhds hwidth hA' (Φ := Φ "I1") (by simpa only [D, w, mul_inv_rev] using hΦ)

/-- Retain the full derivative instead of requiring a negative real square. -/
def rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative : CalculusRule :=
  { recurrence rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction .coth .sinh true (-1) with
    id := "integration.rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative" }

def rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative.heads : List HeadSemantics := []

theorem rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative_holds_real :
    rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative.HoldsForAllExponentsWithHeads rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative.heads], fun E _ => ?_⟩
  intro env hc t hF
  simp only [rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative, rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction, recurrence,
    power, width, angle, affine, z, denominator, Bool.false_eq_true, ite_false, ite_true] at hc hF ⊢
  read_rule at hc hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m at *
  have hwidth : f * (m + 1) ≠ 0 := mul_ne_zero hc.1 hc.2
  have hPn := hF.1.mono fun v hv => PowerDerivativeLaws.real.defined_of_eq_add_int 1 hv
    (by push_cast; rfl : m + 1 = m + (↑(1 : ℤ) : ℝ))
  let w (x : ℝ) := c + d * RealFunctions.coth (a + b * x)
  let D := Real.sinh (a + b * t) ^ 2 * (1 + w t ^ 2)
  have hS : Real.sinh (a + b * t) ≠ 0 := by simpa using hF.2.1.self_of_nhds
  have hw := ((hasDerivAt_coth_linear a b t hS).const_mul d).const_add c
  have hw0 : w t ≠ 0 := hF.2.2.self_of_nhds.elim id (fun h => h.elim (fun h => h.ne') And.left)
  have hA := arccot_slope hw hw0
  have hA' : HasDerivAt (fun x => Real.arctan (w x)⁻¹) ((d * b) * D⁻¹) t := by
    refine hA.congr_deriv ?_
    simp only [D, w, mul_inv_rev, div_eq_mul_inv]
    ring
  have hDn := hF.2.1.mono fun x hx => And.intro hx (show 1 + w x ^ 2 ≠ 0 by positivity)
  refine ⟨⟨hPn, hF.2.1, hDn.mono fun _ h => Or.inl h⟩, fun Φ hΦ => ⟨⟨⟨hPn, hF.2⟩, Or.inl hc⟩, ?_⟩⟩
  simpa only [w, mul_inv_rev, neg_neg, neg_mul] using
    parts_deriv hF.1.self_of_nhds hwidth hA' (Φ := Φ "I1") (by simpa only [D, w, mul_inv_rev] using hΦ)

private def instanceEnv (s : String) : ℝ :=
  if s = "a" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else 1

private theorem instance_tanh_ne : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero (by simp) (Real.cosh_pos _).ne'

private theorem real_instance_61 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P instanceEnv c) ∧
      DefinedWithPowers I P instanceEnv r.body := by
  norm_num [rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReductionFullRealDerivative, rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction, recurrence, width, instanceEnv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    intValue_real_neg_one, instance_tanh_ne, RealFunctions.coth]

private theorem real_instance_62 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P instanceEnv c) ∧
      DefinedWithPowers I P instanceEnv r.body := by
  norm_num [rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReductionFullRealDerivative, rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction, recurrence, width, instanceEnv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    intValue_real_neg_one, instance_tanh_ne, RealFunctions.coth]

private theorem real_instance_64 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P instanceEnv c) ∧
      DefinedWithPowers I P instanceEnv r.body := by
  norm_num [rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReductionFullRealDerivative, rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction, recurrence, width, instanceEnv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    intValue_real_neg_one, instance_tanh_ne, RealFunctions.coth]

end OSR.Rubi
