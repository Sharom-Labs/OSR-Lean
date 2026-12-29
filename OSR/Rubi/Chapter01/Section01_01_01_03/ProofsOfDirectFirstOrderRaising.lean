module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Raising the first affine order without determinants

Differentiate the product with its first exponent raised by one. The
other two differentiated factors give residuals with a lower exponent;
for a linear numerator there is also a residual without that numerator.
The only divisor of the recurrence is `b * (m + 1)`, already nonzero
under the relevant Rubi selectors. No two principal powers are combined.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Raise the first power by differentiating the product, without its root-separation divisors. -/
def rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_03Rule033ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule033ThreeLinearPowersReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:33"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem raise_first_order_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising.conditions rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising.body rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising.result rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising, rubi01_01_01_03Rule033ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hb, hm⟩ := hcs
  obtain ⟨⟨hA, hB⟩, hC⟩ := hF
  have hM := hA.mono fun _ hx => K.defined_add_one hx
  have hN := hB.mono fun _ hx => K.defined_add_neg_one hx
  have hP := hC.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have ha := K.hasDerivAt_comp (f := fun v => a + b * v) hM.self_of_nhds
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hc := K.hasDerivAt_comp (f := fun v => c + d * v) hB.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  have he := K.hasDerivAt_comp (f := fun v => e + f * v) hC.self_of_nhds
    (((hasDerivAt_id' t).const_mul f).const_add e)
  have H := ((((ha.mul hc).mul he).add ((h₁.const_mul (d * n)).const_mul (-1))).add ((h₂.const_mul (f * p)).const_mul (-1))).const_mul (b * (m + 1))⁻¹
  convert H using 1
  · ext v
    simp [Pi.mul_apply, Pi.add_apply]
  · simp only [sub_eq_add_neg, neg_one_mul, Pi.mul_apply]
    field_simp [hb, hm]
    ring_nf

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_03Rule033ThreeLinearPowersReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first power by differentiating the product, without its root-separation divisors. -/
def rubi01_01_01_03Rule034ThreeLinearPowersReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_03Rule034ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule034ThreeLinearPowersReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:34"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule034ThreeLinearPowersReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_03Rule034ThreeLinearPowersReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule034ThreeLinearPowersReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_03Rule034ThreeLinearPowersReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first power by differentiating the product, without its root-separation divisors. -/
def rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:31"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
