module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.PiecewiseLinearIntegrals

@[expose] public section

/-! # Quartic weight over three quadratic radicals -/
namespace OSR.RubiExtension.ThreeBinomialFourthMoment

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev inv (t : Expr) := pwr t (i (-1))
abbrev xx := pwr x (i 2)
abbrev quadU := add (v "a") (mul (v "b") xx)
abbrev quadV := add (v "c") (mul (v "d") xx)
abbrev quadW := add (v "e") (mul (v "f") xx)
abbrev half := inv (i 2)
abbrev minusHalf := mul (i (-1)) half
abbrev minusThreeHalves := mul (i (-3)) half
abbrev base := mul (mul (pwr quadU minusHalf) (pwr quadV minusHalf)) (pwr quadW minusHalf)
abbrev body := mul (pwr x (i 4)) base
abbrev k := mul (mul (mul (i 2) (v "b")) (v "d")) (v "f")
abbrev boundary := mul (mul (v "f") (inv k)) (mul x (mul (mul (pwr quadU half) (pwr quadV half)) (pwr quadW minusHalf)))
abbrev c₀ := mul (mul (v "e") (v "b")) (v "c")
abbrev c₂ := add (mul (v "f") (add (mul (v "b") (v "c")) (mul (v "a") (v "d"))))
  (mul (mul (v "e") (v "b")) (v "d"))
abbrev affineResidual := mul (add c₀ (mul c₂ xx)) base
abbrev secondResidual := mul (mul (pwr quadU minusHalf) (pwr quadV half)) (pwr quadW minusThreeHalves)
abbrev cₛ := mul (v "e") (sub (mul (v "a") (v "f")) (mul (v "b") (v "e")))
abbrev affineCoeff := mul (i (-1)) (inv k)
abbrev secondCoeff := mul (mul (i (-1)) cₛ) (inv k)
abbrev result := add (add boundary (mul affineCoeff (v "I1"))) (mul secondCoeff (v "I2"))
abbrev conditions : List Condition := [.ne k (i 0)]

def rubiExtension01_01_02ThreeBinomialFourthMoment : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialFourthMoment"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", affineResidual), ("I2", secondResidual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900003
  description := "Reduce the quartic weight to the quadratic weight and a second-kind residual"
  provenance := ⟨.derived, []⟩

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem extension_holds (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result
      [("I1", affineResidual), ("I2", secondResidual)] := by
  refine L.reductionHolds_of_hasDerivAt_two_integrals fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let quadU (z : K) := a+b*z^2
  let quadV (z : K) := c+d*z^2
  let quadW (z : K) := e+f*z^2
  let k := 2*b*d*f
  let C₀ := e*b*c
  let C₂ := f*(b*c+a*d)+e*b*d
  let Cₛ := e*(a*f-b*e)
  let j : K := -2⁻¹
  let Y := P.pow (quadU t) j * P.pow (quadV t) j * P.pow (quadW t) j
  let A (z : K) := (f*k⁻¹)*(z*(P.pow (quadU z) 2⁻¹ * P.pow (quadV z) 2⁻¹ * P.pow (quadW z) j))
  let D := t^2*(b*quadV t+d*quadU t)+e*quadU t*quadV t/quadW t
  have hk : k ≠ 0 := by simpa [exprValue,k,b,d,f] using hc.1.2.2
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have hf := right_ne_zero_of_mul hk
  have hpow (z : K) : P.pow z (4:K) = z^4 := by simpa using L.pow.pow_int z 4
  have hhalf : j+1 = 2⁻¹ := by dsimp [j]; ring
  have hthree : j-1 = (-3:K)*2⁻¹ := by dsimp [j]; ring
  have hnon (n : ℤ) : (-2⁻¹ : K) ≠ n := by
    intro h
    have he : (-1:K) = 2*(n:K) := by
      field_simp at h
      linear_combination h
    have h' : (-1:ℤ) = 2*n := by exact_mod_cast he
    omega
  have hargs (z : K) (hz : TermIsDefined I P (Function.update env "x" z) body) :
      P.powDefined (quadU z) j ∧ P.powDefined (quadV z) j ∧ P.powDefined (quadW z) j := by
    simpa [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,L.pow.pow_neg_one,quadU,quadV,quadW,a,b,c,d,e,f,j,hnon,and_assoc] using hz
  obtain ⟨hu,hv,hw⟩ := hargs t hF.self_of_nhds
  have hwu := L.pow.ne_zero _ _ hw
  have dU := hasDerivAt_pow_add_one L.pow hu (hasDerivAt_add_mul_sq a b t)
  have dV := hasDerivAt_pow_add_one L.pow hv (hasDerivAt_add_mul_sq c d t)
  have dW := L.pow.hasDerivAt_comp_div hw (hasDerivAt_add_mul_sq e f t)
  have hA : HasDerivAt A (f*k⁻¹*(Y*D)) t := by
    rw [hhalf] at dU dV
    refine (((hasDerivAt_id t).fun_mul ((dU.fun_mul dV).fun_mul dW)).const_mul (f*k⁻¹)).congr_deriv ?_
    rw [← hhalf, L.pow.pow_add_one _ (L.pow.ne_zero _ _ hu), L.pow.pow_add_one _ (L.pow.ne_zero _ _ hv)]
    simp only [id_eq,Y,D]
    have hW : quadW t = e+f*t^2 := rfl
    field_simp [hwu]
    rw [hW]
    dsimp [j]
    ring
  refine ⟨A, f*k⁻¹*(Y*D), -k⁻¹, -Cₛ*k⁻¹, hA, ?_, ?_⟩
  · have hD : f*D = k*t^4+C₀+C₂*t^2+Cₛ*(quadV t/quadW t) := by
      dsimp [D,k,C₀,C₂,Cₛ]
      field_simp [hwu]
      dsimp [quadU,quadV,quadW]
      ring
    have hVP : P.pow (quadV t) 2⁻¹ = P.pow (quadV t) j * quadV t := by
      rw [← hhalf, L.pow.pow_add_one _ (L.pow.ne_zero _ _ hv)]
    have hWP : P.pow (quadW t) ((-3:K)*2⁻¹) = P.pow (quadW t) j / quadW t := by
      rw [← hthree, L.pow.pow_sub_one _ hwu]
    suffices t^4*Y = f*k⁻¹*(Y*D) + (-k⁻¹)*((C₀+C₂*t^2)*Y) +
        (-Cₛ*k⁻¹)*(P.pow (quadU t) j * P.pow (quadV t) 2⁻¹ * P.pow (quadW t) ((-3:K)*2⁻¹)) by
      simpa [exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,hpow,quadU,quadV,quadW,a,b,c,d,e,f,j,Y,k,C₀,C₂,Cₛ] using this
    have he : P.pow (quadU t) j * P.pow (quadV t) 2⁻¹ * P.pow (quadW t) ((-3:K)*2⁻¹) = Y*(quadV t/quadW t) := by
      rw [hVP,hWP]
      dsimp [Y]
      ring
    rw [he]
    calc
      t^4*Y = k⁻¹*(Y*(k*t^4+C₀+C₂*t^2+Cₛ*(quadV t/quadW t)) - (C₀+C₂*t^2)*Y - Cₛ*(Y*(quadV t/quadW t))) := by
        field_simp [hk]
        ring
      _ = _ := by rw [← hD]; ring
  · filter_upwards [hF] with z hz
    obtain ⟨hu,hv,hw⟩ := hargs z hz
    have hU := L.pow.defined_add_one hu
    have hV := L.pow.defined_add_one hv
    have hW := L.pow.defined_sub_one hw
    rw [hhalf] at hU hV
    rw [hthree] at hW
    refine ⟨?_, ?_, fun Φ => ⟨?_, ?_⟩⟩
    · simp [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,L.pow.pow_neg_one]
      exact ⟨⟨Or.inr hu, Or.inr hv⟩, Or.inr hw⟩
    · simp [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,L.pow.pow_neg_one]
      exact ⟨⟨Or.inr hu, Or.inr hV⟩, Or.inr (by simpa using hW)⟩
    · simp [TermIsDefined,exprValue,Expr.closed,assignmentWithIntegralValues,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        quadU,quadV,quadW,a,b,c,d,e,f,j,hU,hV,hw,hb,hd,hf]
    · simp [exprValue,assignmentWithIntegralValues,Function.update,L.pow.pow_two,L.pow.pow_neg_one,A,quadU,quadV,quadW,a,b,c,d,e,f,j,k,C₀,C₂,Cₛ]

theorem rubiExtension01_01_02ThreeBinomialFourthMoment_holds_real :
    rubiExtension01_01_02ThreeBinomialFourthMoment.HoldsForAllExponents .real := extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02ThreeBinomialFourthMoment_holds_complex :
    rubiExtension01_01_02ThreeBinomialFourthMoment.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.ThreeBinomialFourthMoment
