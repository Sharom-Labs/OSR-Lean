module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EvenPolynomialPrimitives
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Polynomial primitives with one or two shifted powers

The powers of the polynomial bases use the one-step shift on their original
power domains. The power of `x` is different: its exponent is a constant
integer calculated with `Expon`, but is not syntactically closed. In the
current power semantics even the expression for `x¹` obtained this way
requires `x ≠ 0`. A full-domain variant would need a way to express a
computed constant integer power at zero (defined there for nonnegative
exponents), and to extend the polynomial identity in `agree` to zero by
continuity. Treating any exponent that happens to be integral at one point
as constant would not suffice.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The integer exponent in the result is computed from degrees. Away from zero,
its power and derivative can be evaluated as those of an ordinary integer power. -/
private theorem hasDerivAt_degree_power {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {t j : 𝕜} (k : ℤ) (hj : j = k) (ht : t ≠ 0) :
    HasDerivAt (fun x => P.pow x (j + 1)) ((j + 1) * P.pow t j) t := by
  subst hj
  rw [← Int.cast_one, ← Int.cast_add, K.pow_int]
  convert hasDerivAt_zpow (k + 1) t (.inl ht) using 1
  · ext x
    exact K.pow_int x _
  · rw [add_sub_cancel_right]

private theorem polynomial_leading_coefficient {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {E : HeadInterpretation 𝕜}
    (hC : E.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : E.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    {f : PartialFunction 𝕜} (hf : Heads.IsPolynomialFunction f) :
    E.bindDefined Heads.polynomialCoefficient.sym [f] [E.bind Heads.polynomialDegree.sym [f.val] []] ∧
      E.bind Heads.polynomialCoefficient.sym [f.val] [E.bind Heads.polynomialDegree.sym [f.val] []] =
        (Heads.polynomialOfFunction f.val).leadingCoeff := by
  simpa only [Polynomial.leadingCoeff] using
    coefficient_head_eq_polynomial_coeff hC hf _ (exponent_head_eq_natDegree hX f)

/-- The exponent of `x` is a degree expression, so the power requires `x ≠ 0`. -/
def rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero : CalculusRule := {rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm with
  id := "integration.rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero"
  excluded := [.var "x"]}

noncomputable def rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads : List HeadSemantics := rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads

private theorem one_polynomial_power_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning)
    (hA : AgreeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.conditions
      (undefinedAtZerosOf rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.body rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.excluded) rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.result := by
  rw [antiderivativeHoldsForAllExponents_excludedExpressionsNonzero]
  intro env hc t hF
  simp only [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm, List.mem_cons, List.not_mem_nil,
    List.mem_singleton, or_false, forall_eq_or_imp, forall_eq, ExcludedExpressionsNonzeroNear,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, Function.update_idem,
    ite_true, ite_false, true_and, and_true, ne_eq, not_false_eq_true, Expr.closed, Bool.false_eq_true,
    Bool.false_and, Bool.true_and, false_and, false_or, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_neg_one, exists_eq_left', Option.some.injEq,
    exists_const, Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, K.pow_neg_one] at hc hF ⊢
  obtain ⟨⟨hpSome, hp⟩, ⟨hqSome, hq⟩, _, ⟨hdegrees, hden⟩, ⟨⟨_, _⟩, ha⟩, _, _⟩ := hc
  obtain ⟨⟨_, eF⟩, ⟨_, eG⟩⟩ := hdegrees
  let F : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pp" [v], fun v => I.ext.fnDefined "Pp" [v]⟩
  have hFQ : Heads.IsPolynomialFunction F := (hP _ _).1 hp
  have hdF := exponent_head_eq_natDegree hX F
  obtain ⟨hcF, hcFval⟩ := polynomial_leading_coefficient hC hX hFQ
  let G : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Qq" [v], fun v => I.ext.fnDefined "Qq" [v]⟩
  have hGQ : Heads.IsPolynomialFunction G := (hP _ _).1 hq
  have hdG := exponent_head_eq_natDegree hX G
  obtain ⟨hcG, hcGval⟩ := polynomial_leading_coefficient hC hX hGQ
  obtain ⟨DG, hDG, dG⟩ := polynomial_derivative hD hGQ t
  let j := ((Heads.polynomialOfFunction F.val).natDegree : 𝕜) + -1 * ((Heads.polynomialOfFunction G.val).natDegree : 𝕜)
  let k : ℤ := (Heads.polynomialOfFunction F.val).natDegree - (Heads.polynomialOfFunction G.val).natDegree
  have hj : j = k := by dsimp [j, k]; push_cast; ring
  have hpow (v : 𝕜) (hv : v ≠ 0) : P.powDefined v j := by rw [hj]; exact K.int_defined v k hv
  have hpow1 (v : 𝕜) (hv : v ≠ 0) : P.powDefined v (j + 1) := K.defined_add_one (hpow v hv)
  let denom := (((Heads.polynomialOfFunction F.val).natDegree : 𝕜) + env "m" * ((Heads.polynomialOfFunction G.val).natDegree : 𝕜) + 1)
  let cF := (Heads.polynomialOfFunction F.val).leadingCoeff
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, F] at hdF hcF hcFval
  let cG := (Heads.polynomialOfFunction G.val).leadingCoeff
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, G] at hdG hcG hcGval
  rw [hdF, hdG] at hden
  have hden0 : denom ≠ 0 := hden
  have hag := (hA _ _).1 ha t
  dsimp only [PartialFunction.dom, PartialFunction.val] at hag
  obtain ⟨hb, hx⟩ := hF.self_of_nhds
  have hnG : G.val t ≠ 0 := K.ne_zero _ _ hb.2.2
  have hcG0 : cG ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hnG (by
    have hval := polynomialOfFunction_eval hGQ t
    rw [h, Polynomial.eval_zero] at hval
    exact hval.symm))
  have hdenAll : denom * cG ≠ 0 := mul_ne_zero hden0 hcG0
  have domF : F.dom t := (hFQ.choose_spec t).1
  have domG : G.dom t := (hGQ.choose_spec t).1
  dsimp only [Heads.derivative, G] at hDG
  have domDG := hDG.1
  have he := hag (by repeat' first | assumption | apply And.intro) (by
    repeat' first | assumption | apply And.intro
    rw [hdF, hdG]
    exact hpow _ hx)
  rw [hcFval, hcGval, hdF, hdG, hDG.2] at he
  change (denom * cG) * F.val t = cF * P.pow t j * ((j + 1) * G.val t + (env "m" + 1) * t * DG) at he
  refine ⟨hF.mono fun v hv => ?_, ?_⟩
  · have hv0 := hv.2
    have hGv : G.dom v := (hGQ.choose_spec v).1
    have hGv1 := K.defined_add_one hv.1.2.2
    repeat' first | assumption | apply And.intro
    · rw [hdF, hdG]
      exact hpow1 v hv0
    · left
      rw [hcGval, hdF, hdG]
      exact hdenAll
  rw [hcFval, hcGval, hdF, hdG]
  change HasDerivAt (fun v => cF * P.pow v (j + 1) * P.pow (G.val v) (env "m" + 1)
    * (denom * cG)⁻¹) (F.val t * P.pow (G.val t) (env "m")) t
  suffices HasDerivAt (fun v => cF * (P.pow v (j + 1) * P.pow (G.val v) (env "m" + 1))
    * (denom * cG)⁻¹) (F.val t * P.pow (G.val t) (env "m")) t by
    simpa only [mul_assoc] using this
  have hxj := hasDerivAt_degree_power K k hj hx
  have hpq := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_power K hxj dG hb.2.2
  refine ((hpq.const_mul cF).mul_const (denom * cG)⁻¹).congr_deriv ?_
  rw [K.pow_add_one j hx]
  apply (mul_right_cancel₀ hdenAll)
  rw [mul_assoc, inv_mul_cancel₀ hdenAll, mul_one]
  linear_combination -(P.pow (G.val t) (env "m")) * he

/-- The exponent of `x` is a degree expression, so the power requires `x ≠ 0`. -/
def rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero : CalculusRule := {rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm with
  id := "integration.rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero"
  excluded := [.var "x"]}

noncomputable def rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads : List HeadSemantics := rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads

private theorem two_polynomial_power_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning)
    (hA : AgreeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.conditions
      (undefinedAtZerosOf rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.body rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.excluded) rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.result := by
  rw [antiderivativeHoldsForAllExponents_excludedExpressionsNonzero]
  intro env hc t hF
  simp only [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm, List.mem_cons, List.not_mem_nil,
    List.mem_singleton, or_false, forall_eq_or_imp, forall_eq, ExcludedExpressionsNonzeroNear,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, Function.update_idem,
    ite_true, ite_false, true_and, and_true, ne_eq, not_false_eq_true, Expr.closed, Bool.false_eq_true,
    Bool.false_and, Bool.true_and, false_and, false_or, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_neg_one, exists_eq_left', Option.some.injEq,
    exists_const, Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, K.pow_neg_one] at hc hF ⊢
  obtain ⟨⟨hpSome, hp⟩, ⟨hqSome, hq⟩, ⟨hrSome, hr⟩, _, _, ⟨hdegrees, hden⟩, ⟨⟨_, _⟩, ha⟩, _, _, _⟩ := hc
  obtain ⟨⟨⟨_, eF⟩, ⟨_, eG⟩⟩, ⟨_, eH⟩⟩ := hdegrees
  let F : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pp" [v], fun v => I.ext.fnDefined "Pp" [v]⟩
  have hFQ : Heads.IsPolynomialFunction F := (hP _ _).1 hp
  have hdF := exponent_head_eq_natDegree hX F
  obtain ⟨hcF, hcFval⟩ := polynomial_leading_coefficient hC hX hFQ
  let G : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Qq" [v], fun v => I.ext.fnDefined "Qq" [v]⟩
  have hGQ : Heads.IsPolynomialFunction G := (hP _ _).1 hq
  have hdG := exponent_head_eq_natDegree hX G
  obtain ⟨hcG, hcGval⟩ := polynomial_leading_coefficient hC hX hGQ
  let H : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Rr" [v], fun v => I.ext.fnDefined "Rr" [v]⟩
  have hHQ : Heads.IsPolynomialFunction H := (hP _ _).1 hr
  have hdH := exponent_head_eq_natDegree hX H
  obtain ⟨hcH, hcHval⟩ := polynomial_leading_coefficient hC hX hHQ
  obtain ⟨DG, hDG, dG⟩ := polynomial_derivative hD hGQ t
  obtain ⟨DH, hDH, dH⟩ := polynomial_derivative hD hHQ t
  let j := ((Heads.polynomialOfFunction F.val).natDegree : 𝕜) + -1 * ((Heads.polynomialOfFunction G.val).natDegree : 𝕜) + -1 * ((Heads.polynomialOfFunction H.val).natDegree : 𝕜)
  let k : ℤ := (Heads.polynomialOfFunction F.val).natDegree - (Heads.polynomialOfFunction G.val).natDegree - (Heads.polynomialOfFunction H.val).natDegree
  have hj : j = k := by dsimp [j, k]; push_cast; ring
  have hpow (v : 𝕜) (hv : v ≠ 0) : P.powDefined v j := by rw [hj]; exact K.int_defined v k hv
  have hpow1 (v : 𝕜) (hv : v ≠ 0) : P.powDefined v (j + 1) := K.defined_add_one (hpow v hv)
  let denom := (((Heads.polynomialOfFunction F.val).natDegree : 𝕜) + env "m" * ((Heads.polynomialOfFunction G.val).natDegree : 𝕜) + env "n" * ((Heads.polynomialOfFunction H.val).natDegree : 𝕜) + 1)
  let cF := (Heads.polynomialOfFunction F.val).leadingCoeff
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, F] at hdF hcF hcFval
  let cG := (Heads.polynomialOfFunction G.val).leadingCoeff
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, G] at hdG hcG hcGval
  let cH := (Heads.polynomialOfFunction H.val).leadingCoeff
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, H] at hdH hcH hcHval
  rw [hdF, hdG, hdH] at hden
  have hden0 : denom ≠ 0 := hden
  have hag := (hA _ _).1 ha t
  dsimp only [PartialFunction.dom, PartialFunction.val] at hag
  obtain ⟨hb, hx⟩ := hF.self_of_nhds
  have hnG : G.val t ≠ 0 := K.ne_zero _ _ hb.1.2.2
  have hcG0 : cG ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hnG (by
    have hval := polynomialOfFunction_eval hGQ t
    rw [h, Polynomial.eval_zero] at hval
    exact hval.symm))
  have hnH : H.val t ≠ 0 := K.ne_zero _ _ hb.2.2
  have hcH0 : cH ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hnH (by
    have hval := polynomialOfFunction_eval hHQ t
    rw [h, Polynomial.eval_zero] at hval
    exact hval.symm))
  have hdenAll : denom * cG * cH ≠ 0 := mul_ne_zero (mul_ne_zero hden0 hcG0) hcH0
  have domF : F.dom t := (hFQ.choose_spec t).1
  have domG : G.dom t := (hGQ.choose_spec t).1
  have domH : H.dom t := (hHQ.choose_spec t).1
  dsimp only [Heads.derivative, G] at hDG
  have domDG := hDG.1
  dsimp only [Heads.derivative, H] at hDH
  have domDH := hDH.1
  have he := hag (by repeat' first | assumption | apply And.intro) (by
    repeat' first | assumption | apply And.intro
    rw [hdF, hdG, hdH]
    exact hpow _ hx)
  rw [hcFval, hcGval, hcHval, hdF, hdG, hdH, hDG.2, hDH.2] at he
  change (denom * cG * cH) * F.val t = cF * P.pow t j * ((j + 1) * G.val t * H.val t + (env "m" + 1) * t * H.val t * DG + (env "n" + 1) * t * G.val t * DH) at he
  refine ⟨hF.mono fun v hv => ?_, ?_⟩
  · have hv0 := hv.2
    have hGv : G.dom v := (hGQ.choose_spec v).1
    have hGv1 := K.defined_add_one hv.1.1.2.2
    have hHv : H.dom v := (hHQ.choose_spec v).1
    have hHv1 := K.defined_add_one hv.1.2.2
    repeat' first | assumption | apply And.intro
    · rw [hdF, hdG, hdH]
      exact hpow1 v hv0
    · left
      rw [hcGval, hcHval, hdF, hdG, hdH]
      exact hdenAll
  rw [hcFval, hcGval, hcHval, hdF, hdG, hdH]
  change HasDerivAt (fun v => cF * P.pow v (j + 1) * P.pow (G.val v) (env "m" + 1) * P.pow (H.val v) (env "n" + 1)
    * (denom * cG * cH)⁻¹) (F.val t * P.pow (G.val t) (env "m") * P.pow (H.val t) (env "n")) t
  suffices HasDerivAt (fun v => cF * (P.pow v (j + 1) * P.pow (G.val v) (env "m" + 1) * P.pow (H.val v) (env "n" + 1))
    * (denom * cG * cH)⁻¹) (F.val t * P.pow (G.val t) (env "m") * P.pow (H.val t) (env "n")) t by
    simpa only [mul_assoc] using this
  have hxj := hasDerivAt_degree_power K k hj hx
  have hpq := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_power K hxj dG hb.1.2.2
  have hpr := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_power K hpq dH hb.2.2
  refine ((hpr.const_mul cF).mul_const (denom * cG * cH)⁻¹).congr_deriv ?_
  rw [K.pow_add_one j hx, K.pow_add_one (env "m") hnG]
  apply (mul_right_cancel₀ hdenAll)
  rw [mul_assoc, inv_mul_cancel₀ hdenAll, mul_one]
  linear_combination -(P.pow (G.val t) (env "m") * P.pow (H.val t) (env "n")) * he

theorem rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero .real := by
  refine ⟨by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial,
    Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative, Heads.agree], ?_⟩
  intro E hE
  refine ⟨excludedPointsAreIsolated_var, one_polynomial_power_holds _ _ (PowerDerivativeLaws.realWithHeads E) ?_ ?_ ?_ ?_ ?_⟩
  · exact hE Heads.isPolynomial (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialDegree (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact hE Heads.derivative (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact agreeHeadHasItsMeaning_real (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) hE

theorem rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial,
    Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative, Heads.agree], ?_⟩
  intro E hE
  refine ⟨excludedPointsAreIsolated_var, one_polynomial_power_holds _ _ (PowerDerivativeLaws.complexWithHeads E) ?_ ?_ ?_ ?_ ?_⟩
  · exact hE Heads.isPolynomial (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialDegree (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact hE Heads.derivative (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) _ rfl
  · exact agreeHeadHasItsMeaning_complex (by simp [rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedFormAwayFromZero.heads, rubi01_04_01Rule025PolynomialTimesPolynomialPowerClosedForm.heads]) hE

theorem rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero .real := by
  refine ⟨by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial,
    Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative, Heads.agree], ?_⟩
  intro E hE
  refine ⟨excludedPointsAreIsolated_var, two_polynomial_power_holds _ _ (PowerDerivativeLaws.realWithHeads E) ?_ ?_ ?_ ?_ ?_⟩
  · exact hE Heads.isPolynomial (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialDegree (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact hE Heads.derivative (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact agreeHeadHasItsMeaning_real (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) hE

theorem rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial,
    Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative, Heads.agree], ?_⟩
  intro E hE
  refine ⟨excludedPointsAreIsolated_var, two_polynomial_power_holds _ _ (PowerDerivativeLaws.complexWithHeads E) ?_ ?_ ?_ ?_ ?_⟩
  · exact hE Heads.isPolynomial (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact hE Heads.polynomialDegree (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact hE Heads.derivative (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) _ rfl
  · exact agreeHeadHasItsMeaning_complex (by simp [rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedFormAwayFromZero.heads, rubi01_04_01Rule027PolynomialTimesTwoPolynomialPowersClosedForm.heads]) hE

end OSR.Rubi
