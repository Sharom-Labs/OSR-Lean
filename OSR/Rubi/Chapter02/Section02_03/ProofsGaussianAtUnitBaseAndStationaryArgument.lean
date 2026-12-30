module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules010To081
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! If the base is one, the exponential equals one on its unchanged source
wherever the exponent has a value. This avoids dividing by a Gaussian root
containing `log(1)`. The result is the coordinate, not an extension of the
integrand across a pole of the exponent. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem unit_base_antiderivative {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (hpow : ∀ p, P.pow (1 : K) p = 1)
    (u : Expr) : AntiderivativeHoldsForAllExponents I P "x" [.eq (.var "F") (.int 1)]
      (.pow (.var "F") u) (.var "x") := by
  intro env h t _
  have hF := (h _ (List.mem_singleton_self _)).2.2
  change env "F" = ((1 : ℤ) : K) at hF
  rw [Int.cast_one] at hF

  refine ⟨Eventually.of_forall (fun _ => trivial), ?_⟩
  simpa only [evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "F" ≠ "x"), hF, hpow] using
    (show HasDerivAt (fun v => v) 1 t from hasDerivAt_id t)

/-- With unit base the written power is one wherever the exponent is defined. -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithUnitBase : CalculusRule :=
  { rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm with
    id := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm.id ++ "WithUnitBase"
    conditions := [.eq (.var "F") (.int 1)]
    result := .var "x"
    excluded := []
    offCutReal := []
    offCutComplex := [] }

/-- The unit-base variant applies on its whole real source domain. -/
theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithUnitBase_holds_real :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithUnitBase.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| unit_base_antiderivative Real.one_rpow _

/-- The unit-base variant applies on its whole complex source domain. -/
theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithUnitBase_holds_complex :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithUnitBase.HoldsForAllExponents .complex :=
  by
  intro env h t _
  have hF := (h _ (List.mem_singleton_self _)).2.2
  change env "F" = ((1 : ℤ) : ℂ) at hF
  rw [Int.cast_one] at hF
  refine ⟨Eventually.of_forall (fun _ => trivial), ?_⟩
  simpa only [evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "F" ≠ "x"),
    hF, PowerExtension.complex, Complex.one_cpow, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithUnitBase, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm] using (show HasDerivAt (fun v => v) 1 t from hasDerivAt_id t)

/-- The unit-base power is one on the source, excluding the exponent's pole
because the original integrand already has no value there. -/
def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithUnitBase : CalculusRule :=
  { rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm with
    id := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm.id ++ "WithUnitBase"
    conditions := [.eq (.var "F") (.int 1)]
    result := .var "x"
    excluded := []
    offCutReal := []
    offCutComplex := [] }

/-- The unit-base variant applies on its whole real source domain. -/
theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithUnitBase_holds_real :
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithUnitBase.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| unit_base_antiderivative Real.one_rpow _

/-- The unit-base variant applies on its whole complex source domain. -/
theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithUnitBase_holds_complex :
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithUnitBase.HoldsForAllExponents .complex :=
  by
  intro env h t _
  have hF := (h _ (List.mem_singleton_self _)).2.2
  change env "F" = ((1 : ℤ) : ℂ) at hF
  rw [Int.cast_one] at hF
  refine ⟨Eventually.of_forall (fun _ => trivial), ?_⟩
  simpa only [evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "F" ≠ "x"),
    hF, PowerExtension.complex, Complex.one_cpow, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormWithUnitBase, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm] using (show HasDerivAt (fun v => v) 1 t from hasDerivAt_id t)

/-- At `d = 0` the exponent is independent of the integration coordinate.
The primitive multiplies that same power by the coordinate. -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument : CalculusRule :=
  { rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm with
    id := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm.id ++ "WithStationaryArgument"
    conditions := [.eq (.var "d") (.int 0)]
    result := .app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.pow (.var "c") (.int 2))))) (.var "x")
    excluded := []
    offCutReal := []
    offCutComplex := [] }

/-- With no slope in the exponent there is no need for a Gaussian divisor. -/
theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument_holds_real :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument.HoldsForAllExponents .real := by
  intro env h t hF
  have hd := (h _ (List.mem_singleton_self _)).2.2
  change env "d" = ((0 : ℤ) : ℝ) at hd
  rw [Int.cast_zero] at hd
  simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "F" ≠ "x"),
    evalWithPowers, hd, zero_mul, add_zero, Int.cast_ofNat, Int.cast_two] at ⊢
  constructor
  · filter_upwards [hF] with w hw
    simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm, DefinedWithPowers,
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "F" ≠ "x"), evalWithPowers, hd, zero_mul, add_zero,
      Int.cast_ofNat, Int.cast_two, true_and, and_true] at hw ⊢
    exact hw
  · simpa only [mul_one] using
      (show HasDerivAt (fun v : ℝ => v) 1 t from hasDerivAt_id t).const_mul
        ((PowerExtension.real).pow (env "F") (env "a" + env "b" *
          (PowerExtension.real).pow (env "c") 2))

/-- With no slope in the exponent there is no need for a Gaussian divisor. -/
theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument_holds_complex :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument.HoldsForAllExponents .complex := by
  intro env h t hF
  have hd := (h _ (List.mem_singleton_self _)).2.2
  change env "d" = ((0 : ℤ) : ℂ) at hd
  rw [Int.cast_zero] at hd
  simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "F" ≠ "x"),
    evalWithPowers, hd, zero_mul, add_zero, Int.cast_ofNat, Int.cast_two] at ⊢
  constructor
  · filter_upwards [hF] with w hw
    simp only [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormWithStationaryArgument, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm, HasValueOffCuts,
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "F" ≠ "x"), evalWithPowers, hd, zero_mul, add_zero,
      Int.cast_ofNat, Int.cast_two, true_and, and_true] at hw ⊢
    refine ⟨.inl ⟨rfl, 2, ?_, by omega⟩, ?_⟩
    · norm_num [FieldInterpretation.complex, intValue?_eq_some_iff]
    · simpa [Expr.closed] using hw.2
  · simpa only [mul_one] using
      (show HasDerivAt (fun v : ℂ => v) 1 t from hasDerivAt_id t).const_mul
        ((PowerExtension.complex).pow (env "F") (env "a" + env "b" *
          (PowerExtension.complex).pow (env "c") 2))

end OSR.Rubi
