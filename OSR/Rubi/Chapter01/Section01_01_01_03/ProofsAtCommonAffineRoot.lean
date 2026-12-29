module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# A primitive at three proportional affine factors

Raising the first order by one produces a primitive after dividing by the
first slope and the sum of the three resulting orders. Keep the three
powers separate: combining their values could change the principal branch.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem primitive_of_common_root {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c d e f m n p t : 𝕜}
    (hb : b ≠ 0) (hbc : b * c - a * d = 0) (hbe : b * e - a * f = 0)
    (ho : m + n + p + 1 ≠ 0)
    (hx : P.powDefined (a + b * t) m) (hy : P.powDefined (c + d * t) n)
    (hz : P.powDefined (e + f * t) p) :
    HasDerivAt (fun v => (b * (m + n + p + 1))⁻¹ *
      (P.pow (a + b * v) (m + 1) * P.pow (c + d * v) n * P.pow (e + f * v) p))
      (P.pow (a + b * t) m * P.pow (c + d * t) n * P.pow (e + f * t) p) t := by
  have U := ((hasDerivAt_id' t).const_mul b).const_add a
  have V := ((hasDerivAt_id' t).const_mul d).const_add c
  have W := ((hasDerivAt_id' t).const_mul f).const_add e
  have DU := K.hasDerivAt_comp_div (f := fun x => a + b * x) (K.defined_add_one hx) U
  have DV := K.hasDerivAt_comp_div (f := fun x => c + d * x) hy V
  have DW := K.hasDerivAt_comp_div (f := fun x => e + f * x) hz W
  have hU := K.ne_zero _ _ hx
  have hV := K.ne_zero _ _ hy
  have hW := K.ne_zero _ _ hz
  have h1 : (a + b * t) / (c + d * t) * d = b := by
    rw [div_mul_eq_mul_div, div_eq_iff hV]
    linear_combination -hbc
  have h2 : (a + b * t) / (e + f * t) * f = b := by
    rw [div_mul_eq_mul_div, div_eq_iff hW]
    linear_combination -hbe
  convert (((DU.mul DV).mul DW).const_mul ((b * (m + n + p + 1))⁻¹)) using 1
  simp only [Pi.mul_apply, mul_one, K.pow_add_one m hU]
  generalize P.pow (a + b * t) m = A, P.pow (c + d * t) n = B, P.pow (e + f * t) p = C
  have hV' : (a + b * t) * (c + d * t)⁻¹ * d = b := by simpa [div_eq_mul_inv] using h1
  have hW' : (a + b * t) * (e + f * t)⁻¹ * f = b := by simpa [div_eq_mul_inv] using h2
  simp only [div_eq_mul_inv]
  generalize (a + b * t) = u, (c + d * t)⁻¹ = v, (e + f * t)⁻¹ = w at *
  symm
  calc
    _ = (b * (m + n + p + 1))⁻¹ * (A * B * C * ((m + 1) * b * (u * u⁻¹) + n * (u * v * d) + p * (u * w * f))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hU, hV', hW']; field_simp [hb, ho]; ring

/-- At one common affine root the product has a power primitive. -/
def rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot : CalculusRule :=
  {rubi01_01_01_03Rule025ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Rule025ThreeLinearPowersClosedForm.id ++ "AtCommonAffineRoot"
    shape := .antideriv
    integrals := []
    result := .app2 .mul
      (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))
      (.app2 .mul
        (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
        (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
    conditions := [.ne (.var "b") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)] }

private theorem apply_common_root {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot.conditions rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot.body
      rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot, rubi01_01_01_03Rule025ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hb, hbc, hbe, ho⟩ := hcs
  obtain ⟨⟨hU, hV⟩, hW⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  simpa using primitive_of_common_root K hb (by linear_combination hbc) (by linear_combination hbe) ho
    hU.self_of_nhds hV.self_of_nhds hW.self_of_nhds

theorem rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot_holds_real :
    rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot.HoldsForAllExponents .real :=
  apply_common_root FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot_holds_complex :
    rubi01_01_01_03Rule025ThreeLinearPowersClosedFormAtCommonAffineRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_common_root FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- At one common affine root the product has a power primitive. -/
def rubi01_01_01_03Rule026ThreeLinearPowersReductionAtCommonAffineRoot : CalculusRule :=
  {rubi01_01_01_03Rule026ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule026ThreeLinearPowersReduction.id ++ "AtCommonAffineRoot"
    shape := .antideriv
    integrals := []
    result := .app2 .mul
      (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))
      (.app2 .mul
        (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
        (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
    conditions := [.ne (.var "b") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionAtCommonAffineRoot_holds_real :
    rubi01_01_01_03Rule026ThreeLinearPowersReductionAtCommonAffineRoot.HoldsForAllExponents .real :=
  apply_common_root FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionAtCommonAffineRoot_holds_complex :
    rubi01_01_01_03Rule026ThreeLinearPowersReductionAtCommonAffineRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_common_root FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- At one common affine root the product has a power primitive. -/
def rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAtCommonAffineRoot : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm.id ++ "AtCommonAffineRoot"
    shape := .antideriv
    integrals := []
    result := .app2 .mul
      (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))
      (.app2 .mul
        (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
        (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
    conditions := [.ne (.var "b") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAtCommonAffineRoot_holds_real :
    rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAtCommonAffineRoot.HoldsForAllExponents .real :=
  apply_common_root FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAtCommonAffineRoot_holds_complex :
    rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormAtCommonAffineRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_common_root FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- At one common affine root the product has a power primitive. -/
def rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAtCommonAffineRoot : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.id ++ "AtCommonAffineRoot"
    shape := .antideriv
    integrals := []
    result := .app2 .mul
      (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))
      (.app2 .mul
        (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
        (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
    conditions := [.ne (.var "b") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAtCommonAffineRoot_holds_real :
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAtCommonAffineRoot.HoldsForAllExponents .real :=
  apply_common_root FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAtCommonAffineRoot_holds_complex :
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionAtCommonAffineRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_common_root FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
