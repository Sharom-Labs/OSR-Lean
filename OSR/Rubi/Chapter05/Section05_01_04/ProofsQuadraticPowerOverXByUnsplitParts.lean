module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Quadratic powers over x with a linear inverse-angle factor -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the quadratic power in the first residual integral instead of splitting it. -/
def rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower : CalculusRule := { rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction with
  id := "integration.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:9"
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.int (2)) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.int (2)) (.var "p")) (.int (-1))))) (.var "I1"))) (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (2))))) (.int (2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.ne (.var "p") (.int 0)] }

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower.conditions rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower.body rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower.result rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower.integrals := by
  intro env hc t hF
  simp [rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower, rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction, Toolkit.productExpression, Toolkit.sumExpression,
    Toolkit.powerExpression, Section05_01_04.arcsineExpression, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hQ, hA⟩, hX⟩ := hF
  have hp : p ≠ 0 := hc
  have hR := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul
    (r := fun x => 1 + -(c * x) ^ 2) hA (fun _ => by ring)
  have hS : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + (-1)) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hₓ := K.ne_zero_of_ne_zero_or_powDefined_neg_one hX.self_of_nhds
  have hq := K.ne_zero _ _ hQ.self_of_nhds
  have hr := hR.2.self_of_nhds
  have ht := mul_ne_zero (two_ne_zero : (2 : 𝕜) ≠ 0) hp
  have hRI : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c * x) ^ 2) 2 = 0 ∨
      P.powDefined (I.root (1 + -(c * x) ^ 2) 2) (-1) := hR.2.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have qD := K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hQ.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add d)
  have aD := ((hasDerivAt_fun_comp (f := fun v => c * v)
    (ic.hasDerivAt_arcsin (r := 1 + -(c * t) ^ 2) hA.self_of_nhds hr (by ring))
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  refine ((((qD.fun_mul aD).mul_const _).fun_add (h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have shift := K.pow_eq_pow_mul_of_eq_add_nat hq p (p + (-1)) 1 (by push_cast; ring)
  simp only [pow_one] at shift
  rw [shift]
  generalize I.root (1 + -(c * t) ^ 2) 2 = R at hr ⊢
  generalize hQv : d + e * t ^ 2 = Q at hq ⊢
  field_simp
  subst Q
  norm_num
  ring

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower_holds_real : rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower_holds_complex : rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReductionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Keep the quadratic power in the first residual integral instead of splitting it. -/
def rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower : CalculusRule := { rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction with
  id := "integration.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:10"
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.int (2)) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.int (2)) (.var "p")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (2))))) (.int (2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.ne (.var "p") (.int 0)] }

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower.conditions rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower.body rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower.result rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower.integrals := by
  intro env hc t hF
  simp [rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower, rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction, Toolkit.productExpression, Toolkit.sumExpression,
    Toolkit.powerExpression, Section05_01_04.arccosineExpression, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hQ, hA⟩, hX⟩ := hF
  have hp : p ≠ 0 := hc
  have hR := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul
    (r := fun x => 1 + -(c * x) ^ 2) (hA.mono fun _ h => (ic.arccos_iff _).1 h) (fun _ => by ring)
  have hS : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + (-1)) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hₓ := K.ne_zero_of_ne_zero_or_powDefined_neg_one hX.self_of_nhds
  have hq := K.ne_zero _ _ hQ.self_of_nhds
  have hr := hR.2.self_of_nhds
  have ht := mul_ne_zero (two_ne_zero : (2 : 𝕜) ≠ 0) hp
  have hRI : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c * x) ^ 2) 2 = 0 ∨
      P.powDefined (I.root (1 + -(c * x) ^ 2) 2) (-1) := hR.2.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have qD := K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hQ.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add d)
  have aD := ((hasDerivAt_fun_comp (f := fun v => c * v)
    (ic.hasDerivAt_arccos (r := 1 + -(c * t) ^ 2) hA.self_of_nhds hr (by ring))
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  refine ((((qD.fun_mul aD).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have shift := K.pow_eq_pow_mul_of_eq_add_nat hq p (p + (-1)) 1 (by push_cast; ring)
  simp only [pow_one] at shift
  rw [shift]
  generalize I.root (1 + -(c * t) ^ 2) 2 = R at hr ⊢
  generalize hQv : d + e * t ^ 2 = Q at hq ⊢
  field_simp
  subst Q
  norm_num
  ring

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower_holds_real : rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower_holds_complex : rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReductionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
