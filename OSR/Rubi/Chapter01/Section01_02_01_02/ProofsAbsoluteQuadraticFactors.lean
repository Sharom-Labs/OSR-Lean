module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealTrigProductPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # A quadratic sharing a linear factor: real absolute-base reductions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def sharedLinearFactor : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
def sharedQuadratic : Expr := .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
def sharedComplementaryFactor : Expr := .app2 .add
  (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")))
  (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "x"))
def quadraticAbsoluteResidual (quadratic : Bool) (plainLinear : Bool := false) : Expr := .app2 .mul
  (.pow (.app1 .abs (if quadratic then sharedQuadratic else sharedLinearFactor)) (.app2 .add (if plainLinear then .int 1 else .var "m") (.var "p")))
  (.pow (.app1 .abs sharedComplementaryFactor) (if quadratic then .app2 .mul (.int (-1)) (if plainLinear then .int 1 else .var "m") else .var "p"))

def absoluteReduction (r : CalculusRule) (quadratic plainLinear : Bool) : CalculusRule := { r with
  id := r.id ++ "AbsoluteFactors"
  result := .app2 .mul (.app2 .div r.body (quadraticAbsoluteResidual quadratic plainLinear)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual quadratic plainLinear)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

/-- Factoring the quadratic leaves its original sign in the locally constant coefficient. -/
theorem absoluteReduction_holds (r : CalculusRule) (quadratic plainLinear : Bool)
    (hx : r.x = "x") (hs : r.shape = .antiderivRec) (he : r.excluded = []) (hc : r.offCutReal = [])
    (hf : r.body = .app2 .mul (if plainLinear then sharedLinearFactor else .pow sharedLinearFactor (.var "m")) (.pow sharedQuadratic (.var "p"))) :
    (absoluteReduction r quadratic plainLinear).HoldsOffAllCutsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  simp only [absoluteReduction, hs, hx, he, hc, hf, CalculusRule.HoldsOffBranchCutsWithPowers,
    CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers]
  refine L.reduction_holds_of_factor_values (by cases quadratic <;> cases plainLinear <;> decide) ?_
  intro env hc t ht
  read_rule at hc
  generalize ha : env "a" = a, hb : env "b" = b, hc₀ : env "c" = c, hd : env "d" = d,
    he₀ : env "e" = e, hm : env "m" = m₀, hp : env "p" = p at hc ⊢
  obtain ⟨hFactor, he⟩ := hc
  let m : ℝ := if plainLinear then 1 else m₀
  let u (x : ℝ) := d + e * x
  let q (x : ℝ) := a + b * x + c * x ^ 2
  let v (x : ℝ) := b * e + -1 * c * d + c * e * x
  have hq (x : ℝ) : q x * e ^ 2 = u x * v x := by
    dsimp [u, q, v]
    linear_combination hFactor
  have hu : ContinuousAt u t := by unfold u; fun_prop
  have hv : ContinuousAt v t := by unfold v; fun_prop
  have hqCont : ContinuousAt q t := by unfold q; fun_prop
  have hread (x : ℝ) : TermIsDefined I P (Function.update env "x" x)
      (.app2 .mul (if plainLinear then sharedLinearFactor else .pow sharedLinearFactor (.var "m")) (.pow sharedQuadratic (.var "p"))) ↔
      P.powDefined (u x) m ∧ P.powDefined (q x) p := by
    cases plainLinear
    · simp only [Bool.false_eq_true, ite_false, sharedLinearFactor, sharedQuadratic]
      read_rule
      simp only [ha, hb, hc₀, hd, he₀, hm, hp, u, q, m, Bool.false_eq_true, ite_false]
    · simp only [ite_true, sharedLinearFactor, sharedQuadratic]
      read_rule
      simp only [ha, hb, hc₀, hd, he₀, hp, q, m, ite_true]
      refine ⟨fun DQ => ⟨?_, DQ⟩, And.right⟩
      refine Or.inr ⟨?_, 1, by norm_num⟩
      intro h
      exact (mul_ne_zero (L.pow.ne_zero _ _ DQ) (pow_ne_zero 2 he)) (by rw [hq x, h, zero_mul])
  obtain ⟨DU, DQ⟩ := (hread t).1 ht
  have hu0 := L.pow.ne_zero _ _ DU
  have hq0 := L.pow.ne_zero _ _ DQ
  have he0 : (|e| ^ 2 : ℝ) ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 he)
  have hv0 : v t ≠ 0 := fun h => (mul_ne_zero hq0 (pow_ne_zero 2 he)) (by rw [hq t, h, mul_zero])
  let U₁ := if quadratic then q else u
  let p₂ := if quadratic then -m else p
  have hK : ∃ K : ℝ, ∀ᶠ x in 𝓝 t, 0 < |U₁ x| ^ (m+p) * |v x| ^ p₂ ∧
      u x ^ m * q x ^ p = K * (|U₁ x| ^ (m+p) * |v x| ^ p₂) := by
    cases quadratic
    · have hM : ∀ᶠ x in 𝓝 t, 0 < |u x| ∧ 0 < |v x| ∧
          |u x| = 1 * (|u x| ^ (1 : ℝ) * |v x| ^ (0 : ℝ)) ∧
          |q x| = (|e| ^ 2)⁻¹ * (|u x| ^ (1 : ℝ) * |v x| ^ (1 : ℝ)) := by
        filter_upwards [hu.eventually_ne hu0, hv.eventually_ne hv0] with x hU hV
        refine ⟨abs_pos.2 hU, abs_pos.2 hV, by simp, ?_⟩
        have h := congrArg abs (hq x)
        rw [abs_mul, abs_mul, abs_pow] at h
        rw [Real.rpow_one, Real.rpow_one, inv_mul_eq_div]
        exact (eq_div_iff he0).2 h
      obtain ⟨K,hK⟩ := eventually_signed_monomial_powers_mul hu hqCont DU DQ
        (by norm_num) (inv_nonneg.2 (sq_nonneg _)) hM
      exact ⟨K, by simpa [U₁, p₂] using hK⟩
    · have hM : ∀ᶠ x in 𝓝 t, 0 < |q x| ∧ 0 < |v x| ∧
          |u x| = |e| ^ 2 * (|q x| ^ (1 : ℝ) * |v x| ^ (-1 : ℝ)) ∧
          |q x| = 1 * (|q x| ^ (1 : ℝ) * |v x| ^ (0 : ℝ)) := by
        filter_upwards [hqCont.eventually_ne hq0, hv.eventually_ne hv0] with x hQ hV
        refine ⟨abs_pos.2 hQ, abs_pos.2 hV, ?_, by simp⟩
        have h := congrArg abs (hq x)
        rw [abs_mul, abs_mul, abs_pow] at h
        rw [Real.rpow_one, Real.rpow_neg_one, mul_left_comm, ← div_eq_mul_inv]
        simpa only [mul_div_assoc] using (eq_div_iff (abs_ne_zero.2 hV)).2 h.symm
      obtain ⟨K,hK⟩ := eventually_signed_monomial_powers_mul hu hqCont DU DQ
        (sq_nonneg _) (by norm_num) hM
      exact ⟨K, by simpa [U₁, p₂] using hK⟩
  obtain ⟨K, hK⟩ := hK
  refine ⟨K, ?_⟩
  filter_upwards [hK, hu.eventually_ne hu0, hqCont.eventually_ne hq0, hv.eventually_ne hv0] with x ⟨hpos, hprod⟩ hU hQ hV hsrc
  obtain ⟨Du,Dq⟩ := (hread x).1 hsrc
  have hTwo : I.toInt? (2 : ℝ) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have hi2 : ∃ n : ℤ, I.toInt? (2 : ℝ) = some n ∧ (n < 0 → x ≠ 0) :=
    ⟨2, hTwo, by omega⟩
  have hp2 : P.pow x (2 : ℝ) = x ^ 2 := Real.rpow_natCast x 2
  have hAbs (z : ℝ) : I.fnDefined .abs z := trivial
  have Dv (z : ℝ) : P.powDefined |v x| z := Or.inl (abs_pos.2 hV)
  have DU₁ (z : ℝ) : P.powDefined |u x| z := Or.inl (abs_pos.2 hU)
  have DQ₁ (z : ℝ) : P.powDefined |q x| z := Or.inl (abs_pos.2 hQ)
  dsimp only [I, P] at Du Dq hi2 hp2 hAbs Dv DU₁ DQ₁
  cases quadratic <;> cases plainLinear <;>
    dsimp [m] at Du <;>
    simp only [quadraticAbsoluteResidual, Bool.false_eq_true, ite_false, ite_true, sharedLinearFactor, sharedQuadratic, sharedComplementaryFactor] at ⊢ <;> read_rule <;>
    simp only [ha, hb, hc₀, hd, he₀, hm, hp, hp2, Int.cast_one, hi2, true_or, or_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, false_and, false_or, true_and, and_true,
      show d + e * x = u x from rfl, show a + b * x + c * x ^ 2 = q x from rfl,
      show b * e + -c * d + c * e * x = v x by dsimp [v]; ring,
      show (FieldInterpretation.real.withHeadInterpretation E).fn .abs = abs from rfl, neg_one_mul, mul_one, hAbs, Du, Dq, DU₁, DQ₁, Dv] <;>
    dsimp [U₁, p₂, m] at hpos hprod <;>
    simp (config := { failIfUnchanged := false }) only [Real.rpow_one] at hprod <;>
    simp only [PowerExtension.realWithHeads, Real.rpow_one] <;>

    change (_ ≠ 0) ∧ (_ / _ = K) ∧ _ <;>
    exact ⟨hpos.ne', by rw [hprod, mul_div_cancel_right₀ _ hpos.ne'], hprod.symm⟩

/-- Combine the shared real powers without discarding the sign of the original integrand. -/
def rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors : CalculusRule := { rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:24"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.body (quadraticAbsoluteResidual false)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual false)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

def rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors .real := .of_off_all_cuts_real <|
  absoluteReduction_holds rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting false false rfl rfl rfl rfl rfl

private noncomputable def testLeft (k : String) : ℝ :=
  if k = "a" || k = "x" then -2 else if k = "b" then -1 else if k = "m" then 3 else
  if k = "p" then 1 / 2 else 1

example : (∀ c ∈ rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.conditions,
    ConditionHoldsWithPowers .real .real testLeft c) ∧
    DefinedWithPowers .real .real testLeft rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.body := by
  norm_num [testLeft, rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors, rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_natCast]
  exact ⟨3, by norm_num⟩

/-- Combine the shared real powers without discarding the sign of the original integrand. -/
def rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors : CalculusRule := { rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:31"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting.body (quadraticAbsoluteResidual true)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual true)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

def rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors .real := .of_off_all_cuts_real <|
  absoluteReduction_holds rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting true false rfl rfl rfl rfl rfl

private noncomputable def testRight (k : String) : ℝ :=
  if k = "a" then -2 else if k = "b" then -1 else if k = "m" then 1 / 2 else
  if k = "p" then 3 else if k = "x" then 0 else 1

example : (∀ c ∈ rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.conditions,
    ConditionHoldsWithPowers .real .real testRight c) ∧
    DefinedWithPowers .real .real testRight rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.body := by
  norm_num [testRight, rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors, rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_natCast]
  exact ⟨3, by norm_num⟩

/-- Combine the shared real powers without discarding the sign of the original integrand. -/
def rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors : CalculusRule := { rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:27"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting.body (quadraticAbsoluteResidual true)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual true)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

def rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors .real := .of_off_all_cuts_real <|
  absoluteReduction_holds rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting true false rfl rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.conditions,
    ConditionHoldsWithPowers .real .real testRight c) ∧
    DefinedWithPowers .real .real testRight rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.body := by
  norm_num [testRight, rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors, rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_natCast]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
