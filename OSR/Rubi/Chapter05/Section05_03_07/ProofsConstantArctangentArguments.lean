module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Constant inverse tangent factors, without the real-order tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem const_binomial_of_zero {E : HeadInterpretation ℂ} (a b n : ℂ)
    (h : b = 0 ∨ n = 0) (v : ℂ) :
    a + b * (PowerExtension.complexWithHeads E).pow v n = if b = 0 then a else a + b := by
  by_cases b0 : b = 0
  · simp [b0]
  · have h0 := h.resolve_left b0
    have w := (InterpretationLaws.complexWithHeads E).pow.pow_int v 0
    simpa [b0, h0] using congrArg (a + b * ·) w

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule001ArctanOfBinomialReduction with
    id := "integration.rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.var "x") rubi05_03_07Rule001ArctanOfBinomialReduction.body)
    integrals := []
    conditions := [.or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument.heads rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument, rubi05_03_07Rule001ArctanOfBinomialReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key := const_binomial_of_zero (E := E) (env "a") (env "b") (env "n") hc
  let c := I.arctan (if env "b" = 0 then env "a" else env "a" + env "b")
  refine ⟨fun w => w * c, c, (hasDerivAt_id' t).mul_const c |>.congr_deriv (one_mul c), ?_, ?_⟩
  · simp only [key, c, I]
  · exact hF.mono fun w hw => ⟨hw, by simp only [key, c, I]⟩

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule002ArccotOfBinomialReduction with
    id := "integration.rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.var "x") rubi05_03_07Rule002ArccotOfBinomialReduction.body)
    integrals := []
    conditions := [.or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument.heads rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument, rubi05_03_07Rule002ArccotOfBinomialReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key := const_binomial_of_zero (E := E) (env "a") (env "b") (env "n") hc
  let c := I.arctan (if env "b" = 0 then env "a" else env "a" + env "b")⁻¹
  refine ⟨fun w => w * c, c, (hasDerivAt_id' t).mul_const c |>.congr_deriv (one_mul c), ?_, ?_⟩
  · simp only [key, c, I]
  · exact hF.mono fun w hw => ⟨hw, by simp only [key, c, I]⟩

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction with
    id := "integration.rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
    integrals := []
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument.heads rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument, rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key := const_binomial_of_zero (E := E) (env "a") (env "b") (env "n") hc.2
  let c := I.arctan (if env "b" = 0 then env "a" else env "a" + env "b")
  have ht := hF.self_of_nhds
  have hm : (PowerExtension.complexWithHeads E).powDefined t (env "m") := ht.1
  obtain ⟨_, _, _, _, hd⟩ := pow_add_one_and_pow_add_two L hm
  refine ⟨fun w => (PowerExtension.complexWithHeads E).pow w (env "m" + 1) * c * (env "m" + 1)⁻¹, _,
    (hd.mul_const c).mul_const _, ?_, ?_⟩
  · simp only [key, c, I]
    field_simp [hc.1]
  · refine hF.mono fun w hw => ⟨⟨⟨L.powDefined_add_one_iff.2 hw.1, hw.2⟩, hc.1⟩, ?_⟩
    simp only [key, c, I]

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction with
    id := "integration.rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
    integrals := []
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument.heads rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument, rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key := const_binomial_of_zero (E := E) (env "a") (env "b") (env "n") hc.2
  let c := I.arctan (if env "b" = 0 then env "a" else env "a" + env "b")⁻¹
  have ht := hF.self_of_nhds
  have hm : (PowerExtension.complexWithHeads E).powDefined t (env "m") := ht.1
  obtain ⟨_, _, _, _, hd⟩ := pow_add_one_and_pow_add_two L hm
  refine ⟨fun w => (PowerExtension.complexWithHeads E).pow w (env "m" + 1) * c * (env "m" + 1)⁻¹, _,
    (hd.mul_const c).mul_const _, ?_, ?_⟩
  · simp only [key, c, I]
    field_simp [hc.1]
  · refine hF.mono fun w hw => ⟨⟨⟨L.powDefined_add_one_iff.2 hw.1, hw.2⟩, hc.1⟩, ?_⟩
    simp only [key, c, I]

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule045ArctanOfTanhReduction with
    id := "integration.rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.var "x") rubi05_03_07Rule045ArctanOfTanhReduction.body)
    integrals := []
    conditions := [ .eq (.var "b") (.int 0)]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument.heads rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument, rubi05_03_07Rule045ArctanOfTanhReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key (w : ℂ) : env "a" + env "b" * w = env "a" := by simp [hc]
  let c := I.arctan (I.fn .tanh (env "a"))
  refine ⟨fun w => w * c, c, (hasDerivAt_id' t).mul_const c |>.congr_deriv (one_mul c), ?_, ?_⟩
  · simp only [key, c, I]
  · exact hF.mono fun w hw => ⟨hw, by simp only [key, c, I]⟩

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule046ArccotOfTanhReduction with
    id := "integration.rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.var "x") rubi05_03_07Rule046ArccotOfTanhReduction.body)
    integrals := []
    conditions := [ .eq (.var "b") (.int 0)]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument.heads rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument, rubi05_03_07Rule046ArccotOfTanhReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key (w : ℂ) : env "a" + env "b" * w = env "a" := by simp [hc]
  let c := I.arctan (I.fn .tanh (env "a"))⁻¹
  refine ⟨fun w => w * c, c, (hasDerivAt_id' t).mul_const c |>.congr_deriv (one_mul c), ?_, ?_⟩
  · simp only [key, c, I]
  · exact hF.mono fun w hw => ⟨hw, by simp only [key, c, I]⟩

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule047ArctanOfCothReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule047ArctanOfCothReduction with
    id := "integration.rubi05_03_07Rule047ArctanOfCothReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.var "x") rubi05_03_07Rule047ArctanOfCothReduction.body)
    integrals := []
    conditions := [ .eq (.var "b") (.int 0)]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule047ArctanOfCothReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule047ArctanOfCothReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule047ArctanOfCothReductionConstantArgument.heads rubi05_03_07Rule047ArctanOfCothReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule047ArctanOfCothReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule047ArctanOfCothReductionConstantArgument, rubi05_03_07Rule047ArctanOfCothReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key (w : ℂ) : env "a" + env "b" * w = env "a" := by simp [hc]
  let c := I.arctan (I.fn .coth (env "a"))
  refine ⟨fun w => w * c, c, (hasDerivAt_id' t).mul_const c |>.congr_deriv (one_mul c), ?_, ?_⟩
  · simp only [key, c, I]
  · exact hF.mono fun w hw => ⟨hw, by simp only [key, c, I]⟩

/-- When the argument is constant, the correction integral vanishes. -/
def rubi05_03_07Rule048ArccotOfCothReductionConstantArgument : CalculusRule :=
  { rubi05_03_07Rule048ArccotOfCothReduction with
    id := "integration.rubi05_03_07Rule048ArccotOfCothReductionConstantArgument"
    shape := .antideriv
    result := (.app2 .mul (.var "x") rubi05_03_07Rule048ArccotOfCothReduction.body)
    integrals := []
    conditions := [ .eq (.var "b") (.int 0)]
    offCutComplex := []
    description := "Closed form for a constant inverse tangent factor" }

def rubi05_03_07Rule048ArccotOfCothReductionConstantArgument.heads : List HeadSemantics := []

theorem rubi05_03_07Rule048ArccotOfCothReductionConstantArgument_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule048ArccotOfCothReductionConstantArgument.heads rubi05_03_07Rule048ArccotOfCothReductionConstantArgument .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule048ArccotOfCothReductionConstantArgument.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule048ArccotOfCothReductionConstantArgument, rubi05_03_07Rule048ArccotOfCothReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have key (w : ℂ) : env "a" + env "b" * w = env "a" := by simp [hc]
  let c := I.arctan (I.fn .coth (env "a"))⁻¹
  refine ⟨fun w => w * c, c, (hasDerivAt_id' t).mul_const c |>.congr_deriv (one_mul c), ?_, ?_⟩
  · simp only [key, c, I]
  · exact hF.mono fun w hw => ⟨hw, by simp only [key, c, I]⟩

-- Both branches of the binomial condition can give the same constant 1+i.
private def constantBinomialSample (zeroSlope : Bool) : String → ℂ
  | "a" => if zeroSlope then 1 + Complex.I else Complex.I
  | "b" => if zeroSlope then 0 else 1
  | "n" => if zeroSlope then 1 else 0
  | _ => 1

-- At this argument exp(2a)=2i. Both sinh(a) and cosh(a) are nonzero.
private def hyperbolicSampleAngle : ℂ := (Complex.log 2 + (Real.pi : ℂ) / 2 * Complex.I) / 2

private theorem sample_exp : Complex.exp (2 * hyperbolicSampleAngle) = 2 * Complex.I := by
  rw [show 2 * hyperbolicSampleAngle = Complex.log 2 + (Real.pi : ℂ) / 2 * Complex.I by
    unfold hyperbolicSampleAngle; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
    Complex.exp_log (by norm_num)]

private theorem sample_hyperbolic :
    Complex.cosh hyperbolicSampleAngle ≠ 0 ∧ Complex.sinh hyperbolicSampleAngle ≠ 0 ∧
      Complex.tanh hyperbolicSampleAngle = (3 + 4 * Complex.I) / 5 ∧
      ComplexFunctions.coth hyperbolicSampleAngle = (3 - 4 * Complex.I) / 5 := by
  let a := hyperbolicSampleAngle
  have h₁ : 2 * Complex.exp a * Complex.cosh a = 2 * Complex.I + 1 := by
    rw [mul_right_comm, Complex.two_cosh, add_mul, ← Complex.exp_add, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, ← two_mul, sample_exp]
  have h₂ : 2 * Complex.exp a * Complex.sinh a = 2 * Complex.I - 1 := by
    rw [mul_right_comm, Complex.two_sinh, sub_mul, ← Complex.exp_add, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, ← two_mul, sample_exp]
  have hC : Complex.cosh a ≠ 0 := by
    intro h
    rw [h, mul_zero] at h₁
    have := congrArg Complex.re h₁
    norm_num [Complex.add_re, Complex.mul_re] at this
  have hS : Complex.sinh a ≠ 0 := by
    intro h
    rw [h, mul_zero] at h₂
    have := congrArg Complex.re h₂
    norm_num [Complex.sub_re, Complex.mul_re] at this
  refine ⟨hC, hS, ?_, ?_⟩
  · rw [Complex.tanh_eq_sinh_div_cosh, ← mul_div_mul_left _ _ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Complex.exp_ne_zero a))]
    rw [h₂, h₁]
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  · rw [ComplexFunctions.coth, ← mul_div_mul_left _ _ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Complex.exp_ne_zero a))]
    rw [h₁, h₂]
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

private def constantHyperbolicSample : String → ℂ
  | "a" => hyperbolicSampleAngle
  | "b" => 0
  | _ => 1

private theorem constant_arctangent_instance_1 (zeroSlope : Bool) :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantBinomialSample zeroSlope
    let r := rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule001ArctanOfBinomialReduction.conditions[if zeroSlope then 0 else 1]! := by
  dsimp only
  cases zeroSlope <;> simp only [rubi05_03_07Rule001ArctanOfBinomialReductionConstantArgument, rubi05_03_07Rule001ArctanOfBinomialReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [constantBinomialSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_2 (zeroSlope : Bool) :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantBinomialSample zeroSlope
    let r := rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule002ArccotOfBinomialReduction.conditions[if zeroSlope then 0 else 1]! := by
  dsimp only
  cases zeroSlope <;> simp only [rubi05_03_07Rule002ArccotOfBinomialReductionConstantArgument, rubi05_03_07Rule002ArccotOfBinomialReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [constantBinomialSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_5 (zeroSlope : Bool) :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantBinomialSample zeroSlope
    let r := rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.conditions[if zeroSlope then 1 else 2]! := by
  dsimp only
  cases zeroSlope <;> simp only [rubi05_03_07Rule005XPowerTimesArctanOfBinomialReductionConstantArgument, rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [constantBinomialSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_6 (zeroSlope : Bool) :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantBinomialSample zeroSlope
    let r := rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.conditions[if zeroSlope then 1 else 2]! := by
  dsimp only
  cases zeroSlope <;> simp only [rubi05_03_07Rule006XPowerTimesArccotOfBinomialReductionConstantArgument, rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [constantBinomialSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_45 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantHyperbolicSample
    let r := rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule045ArctanOfTanhReduction.conditions[0]! := by
  dsimp only
  simp only [rubi05_03_07Rule045ArctanOfTanhReductionConstantArgument, rubi05_03_07Rule045ArctanOfTanhReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantHyperbolicSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_46 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantHyperbolicSample
    let r := rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule046ArccotOfTanhReduction.conditions[0]! := by
  dsimp only
  simp only [rubi05_03_07Rule046ArccotOfTanhReductionConstantArgument, rubi05_03_07Rule046ArccotOfTanhReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantHyperbolicSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_47 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantHyperbolicSample
    let r := rubi05_03_07Rule047ArctanOfCothReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule047ArctanOfCothReduction.conditions[0]! := by
  dsimp only
  simp only [rubi05_03_07Rule047ArctanOfCothReductionConstantArgument, rubi05_03_07Rule047ArctanOfCothReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantHyperbolicSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

private theorem constant_arctangent_instance_48 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantHyperbolicSample
    let r := rubi05_03_07Rule048ArccotOfCothReductionConstantArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_07Rule048ArccotOfCothReduction.conditions[0]! := by
  dsimp only
  simp only [rubi05_03_07Rule048ArccotOfCothReductionConstantArgument, rubi05_03_07Rule048ArccotOfCothReduction, Bool.false_eq_true, ↓reduceIte,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantHyperbolicSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_neg, Complex.cpow_ofNat,
    zpow_neg, zpow_natCast, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.sub_re, Complex.sub_im, sample_hyperbolic.1, sample_hyperbolic.2.1,
    sample_hyperbolic.2.2.1, sample_hyperbolic.2.2.2]

end OSR.Rubi
