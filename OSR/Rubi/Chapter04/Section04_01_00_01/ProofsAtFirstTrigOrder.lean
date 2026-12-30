module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules018To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def firstSineOrderAngle : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

/-- The linear trigonometric factor is the derivative of the powered base, up to a constant. -/
def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder : CalculusRule :=
  { rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm with
    id := "integration.rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder"
    shape := .antideriv
    result := .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.pow (.app2 .mul (.var "a") (.app1 .cos firstSineOrderAngle)) (.app2 .add (.var "m") (.int 1))))
      (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))
    integrals := []
    substs := []
    conditions := [.eq (.var "n") (.int 1), .ne (.var "a") (.int 0), .ne (.var "f") (.int 0),
      .ne (.var "m") (.int (-1))] }

def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder.heads : List HeadSemantics := []

theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder_holds_complex :
    rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder.heads .complex :=
  .of_off_all_cuts (by decide) <| by
  refine ⟨by trivial, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormAtFirstSineOrder, firstSineOrderAngle] at hc hF ⊢
  slope_values [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨ho, hA, hf, hm⟩ := hc
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hd0 := mul_ne_zero (mul_ne_zero hA hf) hm1
  let Z := fun v : ℂ => a * I.cos (e + f * v)
  have hu : HasDerivAt (fun v : ℂ => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have hZ := ((L.fn.cos _).comp t hu).const_mul a
  have hp := hasDerivAt_pow_add_one L.pow (f := Z) (t := t) (hF.self_of_nhds.1) hZ
  refine ⟨fun v => (-b) * P.pow (Z v) (m + 1) * (a * f * (m + 1))⁻¹, _, ?_, rfl, ?_⟩
  · refine ((hp.const_mul _).mul_const _).congr_deriv ?_
    simp only [ho, L.pow.pow_one]
    field_simp
    ring
  · exact hF.mono fun v h => ⟨⟨L.pow.defined_add_one h.1, hd0⟩, by simp [Z, I, P]⟩

end OSR.Rubi
