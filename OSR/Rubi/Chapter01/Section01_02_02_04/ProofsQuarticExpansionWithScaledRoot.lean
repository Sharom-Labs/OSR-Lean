module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules037To048OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Factoring a quartic without taking the square root of a squared coefficient -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Put `c` outside the square root in both quartic factors. The argument `2 d/e` is positive
by the original guard, even when `2 c² d/e` lies on the complex cut. -/
def rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot : CalculusRule :=
  let term (sign : Int) : Expr :=
    let ratio := .app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))
    let q := .app2 .mul (.var "c") (.app2 .root (.app2 .mul (.int 2) ratio) (.int 2))
    let x := Expr.var "x"
    let factor := .app2 .add (.app2 .add (.app2 .mul (.var "c") ratio)
      (.app2 .mul (.app2 .mul (.int sign) q) x)) (.app2 .mul (.var "c") (.pow x (.int 2)))
    .app2 .mul (.pow (.app2 .mul (.var "f") x) (.var "m")) (.pow factor (.int (-1)))
  { rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.id ++ "ScaledRoot"
    integrals := [("I1", term (-1)), ("I2", term 1)] }

local notation "quartic38" => rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot

theorem rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" (quartic38).conditions (quartic38).body (quartic38).result (quartic38).integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot,
    rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion] at hc hF ⊢
  simp only [assignmentWithIntegrals]
  read_derived at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at hc hF ⊢
  obtain ⟨h, he, hp⟩ := hc
  obtain ⟨hf, hq⟩ := hF
  have ha : a = c * (d * e⁻¹) ^ 2 := by
    field_simp
    linear_combination -h
  have hc : c ≠ 0 := by
    intro h0
    exact hq (by simp [ha, h0])
  have hrad := (L.root_of_pos _ (O.lt_mul _ _ (O.lt_ofNat 2) hp)).1
  have hs := L.root_sq _ hrad
  generalize I.root (2 * (d * e⁻¹)) 2 = s at *
  let A := c * (d * e⁻¹) + -1 * (c * s) * t + c * t ^ 2
  let B := c * (d * e⁻¹) + 1 * (c * s) * t + c * t ^ 2
  have hAB : A * B = c * (a + c * t ^ 4) := by
    dsimp only [A, B]
    rw [ha]
    linear_combination -(c * t) ^ 2 * hs
  have hne : A * B ≠ 0 := hAB.symm ▸ mul_ne_zero hc hq
  have hA := left_ne_zero_of_mul hne
  have hB := right_ne_zero_of_mul hne
  refine ⟨⟨⟨hf, ⟨he, he, hrad⟩, hA⟩, hf, ⟨he, he, hrad⟩, hB⟩, ?_⟩
  change e * 2⁻¹ * (P.pow (f * t) m * A⁻¹) + e * 2⁻¹ * (P.pow (f * t) m * B⁻¹) =
    P.pow (f * t) m * (d + e * t ^ 2) * (a + c * t ^ 4)⁻¹
  have hsum : e * (A + B) = 2 * c * (d + e * t ^ 2) := by
    dsimp only [A, B]
    field_simp
    ring
  have hQ : (a + c * t ^ 4)⁻¹ = c * (A * B)⁻¹ := by
    rw [hAB]
    field_simp
  have hN : d + e * t ^ 2 = e * (A + B) / (2 * c) :=
    (eq_div_iff (mul_ne_zero two_ne_zero hc)).2 (by rw [hsum]; ring)
  rw [hQ, hN]
  field_simp
  ring

/-- Instance: `a = c = d = e = f = 1`, `m = 0`, at `x = 1`. -/
theorem rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot_holds_real :
    (quartic38).HoldsForAllExponents .real :=
  rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot_holds_of_laws
    InterpretationLaws.real .real

/-- Instance: `a = c = I`, `d = e = f = 1`, `m = 0`, at `x = 1`. -/
theorem rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot_holds_complex :
    (quartic38).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionScaledRoot_holds_of_laws
    InterpretationLaws.complex .complex

end OSR.Rubi
