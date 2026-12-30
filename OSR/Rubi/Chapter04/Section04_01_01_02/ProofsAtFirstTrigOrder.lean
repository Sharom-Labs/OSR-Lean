module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def firstCosineOrderAngle : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

/-- The linear trigonometric factor is the derivative of the powered base, up to a constant. -/
def rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder : CalculusRule :=
  { rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder"
    shape := .antideriv
    result := .app2 .mul (.app2 .mul (.var "g")
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin firstCosineOrderAngle))) (.app2 .add (.var "m") (.int 1))))
      (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))
    integrals := []
    substs := []
    conditions := [.eq (.var "p") (.int 1), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0),
      .ne (.var "m") (.int (-1))] }

def rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder_holds_complex :
    rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder.heads .complex :=
  .of_off_all_cuts (by decide) <| by
  refine ⟨by trivial, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionAtFirstCosineOrder, firstCosineOrderAngle] at hc hF ⊢
  slope_values [rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitution] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "g" = g at *
  obtain ⟨ho, hA, hf, hm⟩ := hc
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hd0 := mul_ne_zero (mul_ne_zero hA hf) hm1
  let Z := fun v : ℂ => a + b * I.sin (e + f * v)
  have hu : HasDerivAt (fun v : ℂ => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have hZ := (((L.fn.sin _).comp t hu).const_mul b).const_add a
  have hp := hasDerivAt_pow_add_one L.pow (f := Z) (t := t) (hF.self_of_nhds.2) hZ
  refine ⟨fun v => (g) * P.pow (Z v) (m + 1) * (b * f * (m + 1))⁻¹, _, ?_, rfl, ?_⟩
  · refine ((hp.const_mul _).mul_const _).congr_deriv ?_
    simp only [ho, L.pow.pow_one]
    field_simp
    ring
  · exact hF.mono fun v h => ⟨⟨L.pow.defined_add_one h.2, hd0⟩, by simp [Z, I, P]⟩

end OSR.Rubi
