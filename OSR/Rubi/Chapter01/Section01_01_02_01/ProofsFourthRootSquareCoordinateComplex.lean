module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsFourthRootSquareCoordinate
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Fourth-root substitutions away from the square-coordinate cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut : CalculusRule :=
  { rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate with
    id := "integration.rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:28"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2)))
      (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1")
    offCutComplex := [.pow (.var "x") (.int 2)]
    excluded := []
    conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut.heads rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution, fourthRootSquareCoordinate] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b at hc hF ⊢
    exact ⟨.of_forall fun _ => trivial, hasNonzeroDerivativeNear_const_mul_sq (k := 1) one_ne_zero fun v => by ring⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution, fourthRootSquareCoordinate] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have b0 := hc
  have ni : ¬∃ n : ℤ, (1 * 4⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((1 : ℤ) : ℂ) = ((n * 4 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have := Int.cast_injective h
    omega
  have hD : ∀ w : ℂ, HasStrictDerivAt (fun w : ℂ => a + b * w ^ 2) (2 * b * w) w := fun w =>
    (((hasStrictDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
  have key : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane ∧ v ≠ 0 := by
    filter_upwards [hF] with v ⟨h, hs⟩
    refine ⟨((h.1).resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).resolve_right fun ⟨_, h⟩ => ni h, ?_⟩
    rintro rfl
    exact Complex.slitPlane_ne_zero hs (by simp)
  have hC := eventually_root_sq_ratio_eq_const (t := t) (u := fun v => v) (u' := fun _ => 1) (s := 1) (G := fun v => v ^ 2) Q one_ne_zero
    (fun v => by ring) (by filter_upwards [hF, key] with v h1 h2 using ⟨hasDerivAt_id' v, rootDefined_complex_of_mem_slitPlane E h1.2, h2.2⟩)
  refine ⟨2 * (FieldInterpretation.complex.withHeadInterpretation E).root (t ^ 2) 2 * (b * t)⁻¹, fun v => 4⁻¹ * (PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) (1 * 4⁻¹) * (2 * b * v) * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ ⟨D1, v0⟩ hC
  obtain ⟨y1, hd, y0, yk, yn, -⟩ := hasStrictDerivAt_natural_root_complex E (k := 4) (by norm_num) (κ := 4) (by norm_num) (hD v) D1
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (v ^ 2) 2 := rootDefined_complex_of_mem_slitPlane E hs
  have sq := Q.sq _ r1
  have r0 : (FieldInterpretation.complex.withHeadInterpretation E).root (v ^ 2) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have yi : ((PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) (1 * 4⁻¹) ^ 4 + -1 * a) * b⁻¹ = v ^ 2 := by rw [yk]; field_simp; ring
  have hC' : 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (v ^ 2) 2 * (b * v)⁻¹ = 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (t ^ 2) 2 * (b * t)⁻¹ := by linear_combination (2 * b⁻¹) * hC
  simp only [yi]
  rw [← hC']
  refine ⟨⟨.inr y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) y0) (mul_ne_zero (mul_ne_zero two_ne_zero b0) v0)) (inv_ne_zero D0)⟩,
    ⟨⟨r1, mul_ne_zero b0 v0⟩, rfl⟩, ⟨⟨b0, r1⟩, r0⟩, ?_⟩
  generalize (PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) (1 * 4⁻¹) = Y at y0 yk ⊢
  rw [← yk]
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (v ^ 2) 2 = R at r0 ⊢
  field_simp
  norm_num

def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut : CalculusRule :=
  { rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate with
    id := "integration.rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:32"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2)))
      (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1")
    offCutComplex := [.pow (.var "x") (.int 2)]
    excluded := []
    conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut.heads rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution, fourthRootSquareCoordinate] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "a" = a, env "b" = b at hc hF ⊢
    exact ⟨.of_forall fun _ => trivial, hasNonzeroDerivativeNear_const_mul_sq (k := 1) one_ne_zero fun v => by ring⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution, fourthRootSquareCoordinate] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have b0 := hc
  have ni : ¬∃ n : ℤ, (3 * 4⁻¹ : ℂ) = n := by
    rintro ⟨n, hn⟩
    have h : ((3 : ℤ) : ℂ) = ((n * 4 : ℤ) : ℂ) := by push_cast; rw [← hn]; norm_num
    have := Int.cast_injective h
    omega
  have hD : ∀ w : ℂ, HasStrictDerivAt (fun w : ℂ => a + b * w ^ 2) (2 * b * w) w := fun w =>
    (((hasStrictDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
  have key : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane ∧ v ≠ 0 := by
    filter_upwards [hF] with v ⟨h, hs⟩
    refine ⟨((h.1).resolve_left fun ⟨n, hn, _⟩ => ni ⟨n, hn⟩).resolve_right fun ⟨_, h⟩ => ni h, ?_⟩
    rintro rfl
    exact Complex.slitPlane_ne_zero hs (by simp)
  have hC := eventually_root_sq_ratio_eq_const (t := t) (u := fun v => v) (u' := fun _ => 1) (s := 1) (G := fun v => v ^ 2) Q one_ne_zero
    (fun v => by ring) (by filter_upwards [hF, key] with v h1 h2 using ⟨hasDerivAt_id' v, rootDefined_complex_of_mem_slitPlane E h1.2, h2.2⟩)
  refine ⟨2 * (FieldInterpretation.complex.withHeadInterpretation E).root (t ^ 2) 2 * (b * t)⁻¹, fun v => 4⁻¹ * (PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) (1 * 4⁻¹) * (2 * b * v) * (a + b * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, key, hC] with v ⟨h, hs⟩ ⟨D1, v0⟩ hC
  obtain ⟨y1, hd, y0, yk, yn, -⟩ := hasStrictDerivAt_natural_root_complex E (k := 4) (by norm_num) (κ := 4) (by norm_num) (hD v) D1
  have D0 := Complex.slitPlane_ne_zero D1
  have r1 : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (v ^ 2) 2 := rootDefined_complex_of_mem_slitPlane E hs
  have sq := Q.sq _ r1
  have r0 : (FieldInterpretation.complex.withHeadInterpretation E).root (v ^ 2) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [← sq, h]; simp)
  have yi : ((PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) (1 * 4⁻¹) ^ 4 + -1 * a) * b⁻¹ = v ^ 2 := by rw [yk]; field_simp; ring
  have y2 := yn 3
  rw [Nat.cast_ofNat] at y2
  have hC' : 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (v ^ 2) 2 * (b * v)⁻¹ = 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (t ^ 2) 2 * (b * t)⁻¹ := by linear_combination (2 * b⁻¹) * hC
  simp only [yi]
  rw [← hC', y2]
  refine ⟨⟨.inr y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) y0) (mul_ne_zero (mul_ne_zero two_ne_zero b0) v0)) (inv_ne_zero D0)⟩,
    ⟨⟨r1, mul_ne_zero b0 v0⟩, rfl⟩, ⟨⟨b0, r1⟩, r0⟩, ?_⟩
  generalize (PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) (1 * 4⁻¹) = Y at y0 yk ⊢
  rw [← yk]
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (v ^ 2) 2 = R at r0 ⊢
  field_simp
  norm_num

example :
    let env : String → ℂ := fun k => if k = "a" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut.body ∧ env "x" ^ (2 : ℕ) ∈ Complex.slitPlane := by
  norm_num [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinateAwayFromCut, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "a" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut.body ∧ env "x" ^ (2 : ℕ) ∈ Complex.slitPlane := by
  norm_num [rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinateAwayFromCut, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
