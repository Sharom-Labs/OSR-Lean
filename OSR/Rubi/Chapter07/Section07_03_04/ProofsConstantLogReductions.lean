module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules150To161WithLogarithmsOfQuadraticBinomialAndX
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: inverse hyperbolic reductions with a constant logarithm -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

-- A logarithm of a constant is differentiable even if the value of its
-- argument lies on the principal logarithm's cut.
private theorem hasDerivAt_log_constant_argument (f g t : 𝕜) (u : 𝕜 → 𝕜)
    (g0 : g = 0) : HasDerivAt (fun v => I.ln (f + g * u v)) 0 t := by
  simpa only [g0, zero_mul, add_zero] using (hasDerivAt_const t (I.ln f))

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog : CalculusRule :=
  { rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction with
    id := "integration.rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog"
    conditions := rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.conditions.take 3 ++ [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.conditions rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.body rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.result rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction] at hc ht ⊢
  simp only [List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append] at hc
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, g0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  have hlog := log_ne _ (show I.lnDefined (env "f" + env "g" * t) by tauto)
  have l2 := hasDerivAt_log_constant_argument (I := I) (env "f") (env "g") t (fun v => v) g0
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    (w3.fun_mul l2).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  simp only [g0, zero_mul, mul_zero, add_zero]
  field_simp

theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.heads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.heads],
    fun E _ => rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog : CalculusRule :=
  { rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog"
    conditions := [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.conditions rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.body rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.result rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have g0 : env "g" = 0 := by tauto
  have hlog := log_ne _ (show I.lnDefined (env "f" + env "g" * t ^ 2) by tauto)
  have l3 := hasDerivAt_log_constant_argument (I := I) (env "f") (env "g") t (fun v => v ^ 2) g0
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  simp only [g0, zero_mul, mul_zero, add_zero]
  field_simp
  ring

theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.heads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.heads],
    fun E _ => rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog : CalculusRule :=
  { rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog"
    conditions := [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.conditions rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.body rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.result rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog, rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have g0 : env "g" = 0 := by tauto
  have hlog := log_ne _ (show I.lnDefined (env "f" + env "g" * t ^ 2) by tauto)
  have l3 := hasDerivAt_log_constant_argument (I := I) (env "f") (env "g") t (fun v => v ^ 2) g0
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  simp only [g0, zero_mul, mul_zero, add_zero]
  field_simp
  ring

theorem rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.heads rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.heads],
    fun E _ => rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog : CalculusRule :=
  { rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction with
    id := "integration.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog"
    conditions := rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.conditions.take 1 ++ [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.conditions rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.body rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.result rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction] at hc ht ⊢
  simp only [List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append] at hc
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have g0 : env "g" = 0 := by tauto
  have hlog := log_ne _ (show I.lnDefined (env "f" + env "g" * t ^ 2) by tauto)
  have l3 := hasDerivAt_log_constant_argument (I := I) (env "f") (env "g") t (fun v => v ^ 2) g0
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  simp only [g0, zero_mul, mul_zero, add_zero]
  field_simp
  ring

theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.heads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog.heads],
    fun E _ => rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog : CalculusRule :=
  { rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog"
    conditions := rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.conditions.take 1 ++ [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.conditions rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.body rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.result rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog, rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction] at hc ht ⊢
  simp only [List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append] at hc
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have g0 : env "g" = 0 := by tauto
  have hlog := log_ne _ (show I.lnDefined (env "f" + env "g" * t ^ 2) by tauto)
  have l3 := hasDerivAt_log_constant_argument (I := I) (env "f") (env "g") t (fun v => v ^ 2) g0
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  simp only [g0, zero_mul, mul_zero, add_zero]
  field_simp
  ring

theorem rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.heads rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog.heads],
    fun E _ => rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog : CalculusRule :=
  { rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog"
    conditions := rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.conditions.take 3 ++ [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.conditions rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.body rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.result rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.integrals :=
  rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog_holds_of_laws L ic log_ne

theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.heads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog.heads],
    fun E _ => rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog : CalculusRule :=
  { rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog"
    conditions := [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.conditions rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.body rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.result rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.integrals :=
  rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_of_laws L ic log_ne

theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.heads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.heads],
    fun E _ => rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

/-- The logarithm is constant; its argument need not avoid the complex cut. -/
def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog : CalculusRule :=
  { rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog"
    conditions := rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.conditions.take 1 ++ [.eq (.var "g") (.int 0)]
    offCutComplex := []
    description := "Inverse hyperbolic reduction with a constant logarithm" }

def rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (log_ne : ∀ z, I.lnDefined z → z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.conditions rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.body rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.result rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.integrals :=
  rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog_holds_of_laws L ic log_ne

theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.heads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog.heads],
    fun E _ => rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h => h)⟩

-- Both samples give arctanh the argument 1/2. The constant logarithm
-- is evaluated at -2, which the original parameter test rejects.
private def constantLogSample (reciprocal : Bool) : String → ℂ
  | "g" => 0
  | "f" => -2
  | "e" => -1
  | "x" => if reciprocal then 2 else 1 / 2
  | "a" => 1 - FieldInterpretation.complex.fn .arctanh (1 / 2)
  | _ => 1

private theorem constant_log_instance_128 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample true
    let r := rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.conditions[3]! := by
  dsimp only
  simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionConstantLog, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_146 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample false
    let r := rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_147 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample true
    let r := rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog, rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_154 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample false
    let r := rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.conditions[1]! := by
  dsimp only
  simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionConstantLog, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_155 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample true
    let r := rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.conditions[1]! := by
  dsimp only
  simp only [rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReductionConstantLog, rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_128_copy :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample true
    let r := rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.conditions[3]! := by
  dsimp only
  simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01ConstantLog, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_146_copy :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample false
    let r := rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem constant_log_instance_154_copy :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := constantLogSample false
    let r := rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.conditions[1]! := by
  dsimp only
  simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01ConstantLog, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01,
    List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantLogSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

end OSR.Rubi
