module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Expansions with a square root of a cubic binomial and a linear denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

local notation "cubic49" => rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion

theorem rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_of_laws [CharZero 𝕜]
    (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" (cubic49).conditions (cubic49).body (cubic49).result (cubic49).integrals := by
  refine L.reduction_holds_near_point (derivative% cubic49) rfl (by decide) fun env hc t hF hN => ?_
  simp only [rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion] at hc hF hN ⊢
  simp only [assignmentWithIntegrals]

  read_derived at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF hN ⊢
  obtain ⟨_, ha, hb, _, hd⟩ := hc
  obtain ⟨hs, hn⟩ := hF
  have h0 : a + b * t ^ 3 ≠ 0 := by
    exact O.base_ne_zero_of_eventually_pow_defined (f := fun v => a + b * v ^ 3) (a := a) (b := b) 2 (hN.mono fun _ h => h.1) (fun _ => rfl) ha hb
  have sq := L.root_sq _ hs
  have nz : I.root (a + b * t ^ 3) 2 ≠ 0 := fun h => h0 (by rw [← sq, h, zero_pow two_ne_zero])
  have hd3 := pow_ne_zero 3 hd
  refine ⟨⟨⟨hs, nz⟩, ⟨hs, nz⟩, hs, mul_ne_zero hn nz⟩, ⟨⟨hd, hd3⟩, hd3⟩, ?_⟩
  generalize I.root (a + b * t ^ 3) 2 = s at *
  field_simp
  linear_combination (norm := ring1) -(d ^ 3) * sq

/-- Instance: `a = 2`, `b = c = d = 1`, at `x = 1`. -/
theorem rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_real :
    (cubic49).HoldsForAllExponents .real :=
  rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_of_laws InterpretationLaws.real .real

/-- Instance: `a = 2`, `b = c = d = 1`, at `x = I`. -/
theorem rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_complex :
    (cubic49).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_of_laws InterpretationLaws.complex .complex

local notation "cubic34" => rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion
local notation "cubic35" => rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion

theorem rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜]
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (cubic34).conditions (cubic34).body (cubic34).result (cubic34).integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion] at hc hF ⊢
  simp only [assignmentWithIntegrals]
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨hs, hp⟩ := hF
  have hl := left_ne_zero_of_mul hp
  have hr := right_ne_zero_of_mul hp
  have hk := mul_ne_zero (by norm_num : (3 : 𝕜) ≠ 0) hc.2.1
  refine ⟨⟨⟨hs, hr⟩, hs, hp⟩, ⟨hk, hk⟩, ?_⟩
  generalize I.root (a + b * t ^ 3) 2 = s at *
  field_simp [hc.2.1]
  ring

theorem rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜]
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (cubic35).conditions (cubic35).body (cubic35).result (cubic35).integrals := by
  refine L.reduction_holds (derivative% cubic35) rfl (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion] at hc hF ⊢
  simp only [assignmentWithIntegrals]
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨eq, hc, hd, ha, _⟩ := hc
  have hden : b * c ^ 3 + -1 * 28 * a * d ^ 3 ≠ 0 := by
    intro h0
    -- Substitute the putative zero into the quadratic coefficient relation.
    have h : 216 * (a * d ^ 3) ^ 2 = 0 := by
      linear_combination eq - (b * c ^ 3 + 8 * a * d ^ 3) * h0
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 3 hd))) h
  obtain ⟨hs, hp⟩ := hF
  have hl := left_ne_zero_of_mul hp
  have hr := right_ne_zero_of_mul hp
  have hk := mul_ne_zero hc hden
  refine ⟨⟨⟨hs, hr⟩, hs, hp⟩, ⟨hk, hk⟩, ?_⟩
  generalize I.root (a + b * t ^ 3) 2 = s at *
  generalize hw : b * c ^ 3 + -1 * 28 * a * d ^ 3 = w at hden hk ⊢
  field_simp
  subst w
  ring

/-- Instance: `a = c = d = 1`, `b = 4`, at `x = 0`. -/
theorem rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real :
    (cubic34).HoldsForAllExponents .real :=
  rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLaws.real

/-- Instance: `a = c = d = 1`, `b = 4`, at `x = 0`. -/
theorem rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_complex :
    (cubic34).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule034OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- Instance: `a = c = d = 1`, `b = 10 + 6 √3`, at `x = 0`. -/
theorem rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real :
    (cubic35).HoldsForAllExponents .real :=
  rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLaws.real

/-- Instance: `a = c = d = 1`, `b = 10 + 6 √3`, at `x = 0`. -/
theorem rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_complex :
    (cubic35).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule035OneOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
