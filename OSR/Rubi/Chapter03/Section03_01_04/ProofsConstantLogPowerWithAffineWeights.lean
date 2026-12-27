module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsBalancedWeightedLogarithmPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Constant logarithm power in the affine weight recurrence

When `b n p = 0` the logarithm power is constant, even if the logarithm
argument lies on the principal cut. The order-balancing correction may
remain, but the correction which lowers `p` is absent.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def balancedWeightLogIsConstant : Condition :=
  .eq (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)

def balancedWeightLogWeight (raiseX raiseAffine : Bool) : Expr :=
  .app2 .mul
    (.pow (.app2 .mul (.var "f") (.var "x"))
      (if raiseX then .app2 .add (.var "m") (.int 1) else .var "m"))
    (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (if raiseAffine then .app2 .add (.var "q") (.int 1) else .var "q"))

def balancedWeightLogPower : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln binomialWeightLogArgument))) (.var "p")

def balancedWeightLogBoundary : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (balancedWeightLogWeight true true)) balancedWeightLogPower)
    (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))

def balancedWeightLogOrder : Expr := .app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)

def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower : CalculusRule :=
  { rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower"
    conditions := [.eq balancedWeightLogOrder (.int 0), affineWeightLogDenominator, balancedWeightLogIsConstant]
    offCutComplex := []
    shape := .antideriv
    result := balancedWeightLogBoundary
    integrals := []
    description := "Integrate a balanced affine weight times a constant logarithm power" }

def rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower : CalculusRule :=
  { rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower"
    conditions := [affineWeightLogDenominator, balancedWeightLogIsConstant]
    offCutComplex := []
    result := .app2 .add balancedWeightLogBoundary
      (.app2 .mul (.app2 .mul balancedWeightLogOrder
        (.pow (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", .app2 .mul (balancedWeightLogWeight false true) balancedWeightLogPower)]
    description := "Raise the affine weight times a constant logarithm power with one correction" }

private theorem balanced_weight_boundary_derivative (f d e m q t C : ℂ)
    (hM : PowerExtension.complex.powDefined (f * t) m)
    (hQ : PowerExtension.complex.powDefined (d + e * t) q)
    (hd : d ≠ 0) (hq : q + 1 ≠ 0) :
    HasDerivAt (fun x : ℂ => -(f * x) ^ (m + 1) * (d + e * x) ^ (q + 1) * C * (d * f * (q + 1))⁻¹)
      ((f * t) ^ m * (d + e * t) ^ q * C -
        (m + q + 2) * (d * (q + 1))⁻¹ * ((f * t) ^ m * (d + e * t) ^ (q + 1) * C)) t := by
  have K := PowerDerivativeLaws.complex
  have hM0 := K.ne_zero _ _ hM
  have hQ0 := K.ne_zero _ _ hQ
  have hM1 := K.defined_of_eq_add_int 1 hM (by push_cast; ring : m + 1 = m + (1 : ℤ))
  have hQ1 := K.defined_of_eq_add_int 1 hQ (by push_cast; ring : q + 1 = q + (1 : ℤ))
  have hDM := K.hasDerivAt_comp_div (f := fun x => f * x) hM1 ((hasDerivAt_id' t).const_mul f)
  have hDQ := K.hasDerivAt_comp_div (f := fun x => d + e * x) hQ1 (((hasDerivAt_id' t).const_mul e).const_add d)
  refine (((hDM.fun_neg.fun_mul hDQ).mul_const C).mul_const _).congr_deriv ?_
  have hm1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := K.pow_add_one m hM0
  have hq1 : (d + e * t) ^ (q + 1) = (d + e * t) ^ q * (d + e * t) := K.pow_add_one q hQ0
  have hf := left_ne_zero_of_mul hM0
  have ht := right_ne_zero_of_mul hM0
  simp only [PowerExtension.complex, hm1, hq1]
  generalize hD : d + e * t = D at *
  field_simp [hQ0]
  subst D
  ring

private theorem balanced_weight_log_eq (a b c n p : ℂ) (h : (b = 0 ∨ n = 0) ∨ p = 0) (v t : ℂ) :
    (a + b * Complex.log (c * v ^ n)) ^ p = (a + b * Complex.log (c * t ^ n)) ^ p := by
  rcases h with (hb | hn) | hp <;> simp [*]

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_complex :
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction,
    balancedWeightLogWeight, balancedWeightLogPower, balancedWeightLogBoundary, balancedWeightLogOrder,
    binomialWeightLogArgument, affineWeightLogDenominator, balancedWeightLogIsConstant,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n, env "p" = p, env "q" = q at *
  have K := PowerDerivativeLaws.complex
  simp only [K.pow_neg_one] at *
  obtain ⟨heq, ⟨hd, hq⟩, hconst⟩ := hc
  obtain ⟨⟨hM, hQ⟩, ⟨hX, hLog⟩, hP⟩ := hF
  have hM1 := hM.mono fun v h => K.defined_of_eq_add_int 1 h (by push_cast; ring : m + 1 = m + (1 : ℤ))
  have hQ1 := hQ.mono fun v h => K.defined_of_eq_add_int 1 h (by push_cast; ring : q + 1 = q + (1 : ℤ))
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ hM.self_of_nhds)
  have hD := balanced_weight_boundary_derivative f d e m q t ((a + b * Complex.log (c * t ^ n)) ^ p)
    hM.self_of_nhds hQ.self_of_nhds hd hq
  rw [heq, zero_mul, zero_mul, sub_zero] at hD
  refine ⟨by tauto, hasDerivAt_congr_of_forall_eq hD (fun v => ?_) rfl⟩
  rw [show PowerExtension.complex.pow = HPow.hPow by rfl,
    show FieldInterpretation.complex.ln = Complex.log by rfl, balanced_weight_log_eq a b c n p hconst v t]
  ring

/-- The sample has `c = -1` and `n = 0`, so the logarithm lies on its cut. -/
def balancedWeightLogCutSample (k : String) : ℂ :=
  if k = "c" then -1 else if k = "b" then 0 else balancedWeightLogSample k

def BalancedWeightLogCutInstance (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex
    balancedWeightLogCutSample c) ∧
  DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update balancedWeightLogCutSample "x" 1) r.body

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_instance :
    BalancedWeightLogCutInstance rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower := by
  norm_num [BalancedWeightLogCutInstance, balancedWeightLogCutSample, balancedWeightLogSample,
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, balancedWeightLogOrder, affineWeightLogDenominator, balancedWeightLogIsConstant,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_complex :
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _ _
  intro env hc t hF
  simp [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction,
    balancedWeightLogWeight, balancedWeightLogPower, balancedWeightLogBoundary, balancedWeightLogOrder,
    binomialWeightLogArgument, affineWeightLogDenominator, balancedWeightLogIsConstant,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n, env "p" = p, env "q" = q at *
  have K := PowerDerivativeLaws.complex
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hd, hq⟩, hconst⟩ := hc
  obtain ⟨⟨hM, hQ⟩, ⟨hX, hLog⟩, hP⟩ := hF
  have hM1 := hM.mono fun v h => K.defined_of_eq_add_int 1 h (by push_cast; ring : m + 1 = m + (1 : ℤ))
  have hQ1 := hQ.mono fun v h => K.defined_of_eq_add_int 1 h (by push_cast; ring : q + 1 = q + (1 : ℤ))
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ hM.self_of_nhds)
  have hD := balanced_weight_boundary_derivative f d e m q t ((a + b * Complex.log (c * t ^ n)) ^ p)
    hM.self_of_nhds hQ.self_of_nhds hd hq
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  change HasDerivAt (Φ "I1") ((f * t) ^ m * (d + e * t) ^ (q + 1) *
    (a + b * Complex.log (c * t ^ n)) ^ p) t at hΦ
  refine hasDerivAt_congr_of_forall_eq (hD.fun_add (hΦ.const_mul ((m + q + 2) * (d * (q + 1))⁻¹))) (fun v => ?_) ?_
  · rw [show PowerExtension.complex.pow = HPow.hPow by rfl,
      show FieldInterpretation.complex.ln = Complex.log by rfl, balanced_weight_log_eq a b c n p hconst v t]
    ring
  · simp only [PowerExtension.complex, FieldInterpretation.complex]
    ring

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_instance :
    BalancedWeightLogCutInstance rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower := by
  norm_num [BalancedWeightLogCutInstance, balancedWeightLogCutSample, balancedWeightLogSample,
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, balancedWeightLogOrder, affineWeightLogDenominator, balancedWeightLogIsConstant,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

end OSR.Rubi
