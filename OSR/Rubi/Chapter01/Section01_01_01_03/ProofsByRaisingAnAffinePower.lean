module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Affine power reductions with no determinant divisor

Raise one order by integration by parts, without requiring the affine
factors to be distinct. All changes to the power orders are integers.
For the balanced reduction at `m = -1`, raise `n` instead.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Rule024ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule024ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem apply_first {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower.conditions rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower.body
      rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower.result rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower, rubi01_01_01_03Rule024ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hk, ho⟩ := hcs
  obtain ⟨⟨hU, hV⟩, hW⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  have hN := hV.mono fun _ hx => K.defined_add_neg_one hx
  have hP := hW.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have hu := K.hasDerivAt_comp (f := fun v => a + b * v) hM.self_of_nhds
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hv := K.hasDerivAt_comp (f := fun v => c + d * v) hV.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  have hw := K.hasDerivAt_comp (f := fun v => e + f * v) hW.self_of_nhds
    (((hasDerivAt_id' t).const_mul f).const_add e)
  have D := ((((hu.mul hv).mul hw).sub (h₁.const_mul (d * n))).sub
    (h₂.const_mul (f * p))).const_mul ((b * (m + 1))⁻¹)
  convert D using 1
  · ext y
    simp [Pi.mul_apply, sub_eq_add_neg]
  · simp only [sub_eq_add_neg, Pi.mul_apply, mul_one]
    field_simp [hk, ho]
    ring_nf

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Rule024ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Rule026ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule026ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the second order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower : CalculusRule :=
  {rubi01_01_01_03Rule026ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule026ThreeLinearPowersReduction.id ++ "ByRaisingSecondAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem apply_second {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower.conditions rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower.body
      rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower.result rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower, rubi01_01_01_03Rule026ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hk, ho⟩ := hcs
  obtain ⟨⟨hU, hV⟩, hW⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_neg_one hx
  have hN := hV.mono fun _ hx => K.defined_add_one hx
  have hP := hW.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have hu := K.hasDerivAt_comp (f := fun v => a + b * v) hU.self_of_nhds
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hv := K.hasDerivAt_comp (f := fun v => c + d * v) hN.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  have hw := K.hasDerivAt_comp (f := fun v => e + f * v) hW.self_of_nhds
    (((hasDerivAt_id' t).const_mul f).const_add e)
  have D := ((((hu.mul hv).mul hw).sub (h₁.const_mul (b * m))).sub
    (h₂.const_mul (f * p))).const_mul ((d * (n + 1))⁻¹)
  convert D using 1
  · ext y
    simp [Pi.mul_apply, sub_eq_add_neg]
  · simp only [sub_eq_add_neg, Pi.mul_apply, mul_one]
    field_simp [hk, ho]
    ring_nf

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower_holds_real :
    rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower.HoldsForAllExponents .real :=
  apply_second FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower_holds_complex :
    rubi01_01_01_03Rule026ThreeLinearPowersReductionByRaisingSecondAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_second FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Rule028ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Rule028ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule028ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Rule028ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Rule028ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Rule067ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Rule067ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule067ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Rule067ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Rule067ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the second order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingSecondAffinePower : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.id ++ "ByRaisingSecondAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingSecondAffinePower_holds_real :
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingSecondAffinePower.HoldsForAllExponents .real :=
  apply_second FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingSecondAffinePower_holds_complex :
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionByRaisingSecondAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_second FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the first order by the product rule instead of dividing by affine determinants. The residuals retain the original power branches. -/
def rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionByRaisingFirstAffinePower : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReduction.id ++ "ByRaisingFirstAffinePower"
    result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "p")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_real :
    rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .real :=
  apply_first FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionByRaisingFirstAffinePower_holds_complex :
    rubi01_01_01_03Version4_16Rule059ThreeLinearPowersReductionByRaisingFirstAffinePower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_first FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raise the powered numerator and differentiate the reciprocal product,
rather than divide by either affine determinant. -/
def rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct : CalculusRule :=
  {rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction with
    id := rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction.id ++ "ByDifferentiatingReciprocalProduct"
    result := (.app2 .mul (.pow (.app2 .mul (.var "f") (.app2 .add (.var "p") (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-2)))))]
    conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem apply_reciprocal {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.conditions rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.body
      rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.result rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct, rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "p" = p at *
  obtain ⟨hf, hp⟩ := hcs
  obtain ⟨hW, hUV⟩ := hF
  have hNZ := hUV.mono fun _ h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have h₂ : ∀ᶠ x in 𝓝 t, (a + b * x ≠ 0 ∧ c + d * x ≠ 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-2) := hNZ.mono fun _ h => Or.inl (mul_ne_zero_iff.mp h)
  have hM := hW.mono fun _ h => K.defined_add_one h
  refine ⟨by tauto, fun Φ hj => ⟨by tauto, ?_⟩⟩
  have hu := ((hasDerivAt_id' t).const_mul b).const_add a
  have hv := ((hasDerivAt_id' t).const_mul d).const_add c
  have dw := K.hasDerivAt_comp (f := fun v => e + f * v) hM.self_of_nhds
    (((hasDerivAt_id' t).const_mul f).const_add e)
  have du := (hu.mul hv).inv hNZ.self_of_nhds
  convert (((dw.mul du).add hj).const_mul ((f * (p + 1))⁻¹)) using 1
  · ext v
    simp [Pi.mul_apply, Pi.add_apply]
  · simp only [add_sub_cancel_right, mul_one, Pi.mul_apply, Pi.inv_apply]
    rw [show (-2 : 𝕜) = ((-2 : ℤ) : 𝕜) by norm_num, K.pow_int]
    simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv_rev]
    generalize (a + b * t)⁻¹ = u, (c + d * t)⁻¹ = v
    field_simp [hf, hp]
    ring

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct_holds_real :
    rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.HoldsForAllExponents .real :=
  apply_reciprocal FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct_holds_complex :
    rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_reciprocal FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
