module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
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
def rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:10"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "h") (.var "I3")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem raise_first_order_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.conditions rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.body rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.result rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising, rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p, env "g" = g, env "h" = h at *
  obtain ⟨hb, hm⟩ := hcs
  obtain ⟨⟨hA, hB⟩, hC⟩ := hF
  have hM := hA.mono fun _ hx => K.defined_add_one hx
  have hN := hB.mono fun _ hx => K.defined_add_neg_one hx
  have hP := hC.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ h₃ => ⟨by tauto, ?_⟩⟩
  have ha := K.hasDerivAt_comp (f := fun v => a + b * v) hM.self_of_nhds
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hc := K.hasDerivAt_comp (f := fun v => c + d * v) hB.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  have he := K.hasDerivAt_comp (f := fun v => e + f * v) hC.self_of_nhds
    (((hasDerivAt_id' t).const_mul f).const_add e)
  have hl := ((hasDerivAt_id' t).const_mul h).const_add g
  have H := ((((((ha.mul hc).mul he).mul hl).add ((h₁.const_mul (d * n)).const_mul (-1))).add ((h₂.const_mul (f * p)).const_mul (-1))).add ((h₃.const_mul h).const_mul (-1))).const_mul (b * (m + 1))⁻¹
  convert H using 1
  · ext v
    simp [Pi.mul_apply, Pi.add_apply]
  · simp only [sub_eq_add_neg, neg_one_mul, Pi.mul_apply]
    field_simp [hb, hm]
    ring_nf

theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first power by differentiating the product, without its root-separation divisors. -/
def rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:11"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "h") (.var "I3")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first power by differentiating the product, without its root-separation divisors. -/
def rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:10"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "h") (.var "I3")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first power by differentiating the product, without its root-separation divisors. -/
def rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReduction.id ++ "ByDirectOrderRaising"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:11"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "h") (.var "I3")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_real :
    rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .real :=
  raise_first_order_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising_holds_complex :
    rubi01_01_01_04Version4_16Rule011ThreeLinearPowersTimesLinearReductionByDirectOrderRaising.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  raise_first_order_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
