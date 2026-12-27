module

import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsQuadraticCubeRootAbsoluteLogarithms
public import OSR.Toolkit.BranchCutLogarithm
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Rubi.Chapter01.Section01_02_01_05.Lemmas.QuadraticCubeRootArctanLog
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.IntegerExponents
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The logarithm arguments and the principal arctangent cut test in the printed result. -/
def quadraticCubeRootCuts : Expr → List Expr
  | .app1 .ln e => [e]
  | .app1 .arctan e => [.app2 .add (.int 1) (.pow e (.int 2))]
  | .app2 _ a b | .pow a b => quadraticCubeRootCuts a ++ quadraticCubeRootCuts b
  | _ => []

/-- The printed closed form, with the cuts of the two logarithms and arctangent left out. -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
    id := "integration.rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts"
    offCutComplex := quadraticCubeRootCuts rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result }

/-- No additional semantic heads. -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- The printed formula holds away from the principal cuts of its two logarithms and arctangent. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts.heads .complex := by
  apply holdsForAllExponentsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts.heads])
  · intro E _
    apply branchCutsAreThin_of_varying_bases
    intro env hc t _ hF e he
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm,
      quadraticCubeRootCuts, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at hc hF
    slope_values [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at hc hF
    generalize env "a" = a, env "c" = c, hdv : env "d" = d, hfv : env "f" = f, hgv : env "g" = g, hhv : env "h" = h at hc hF
    obtain ⟨_, hcg, a0, g0, h0, _, _, f0⟩ := hc
    have ha : a.im = 0 ∧ 0 < a.re := ⟨a0.2.1, a0.2.2⟩
    let k := 3 * h * g⁻¹
    let U (v : ℂ) := k * v
    let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
    let D : ℂ := ComplexFunctions.sqrt 3
    have k0 : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) (inv_ne_zero g0)
    have B3 : B ^ 3 = 2 := by dsimp only [B]; rw [← Complex.cpow_nat_mul]; norm_num
    have D0 : D ≠ 0 := by dsimp only [D]; rw [complex_sqrt_three]; exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 3)
    have L := InterpretationLaws.complexWithHeads E
    have dD := (L.root_of_pos 3 (by change (0 : ℂ).im = 0 ∧ (3 : ℂ).im = 0 ∧ (0 : ℂ).re < (3 : ℂ).re; norm_num)).1
    have bcut : (2 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    have ka : c = -a * k ^ 2 := by dsimp only [k]; field_simp; linear_combination hcg
    have hQ (v : ℂ) : a + c * v ^ 2 = a * (1 - U v ^ 2) := by rw [ka]; dsimp only [U]; ring
    have hdom : ∀ᶠ v in 𝓝 t, 1 - U v ∈ Complex.slitPlane ∧ 1 + U v ∈ Complex.slitPlane := hF.mono fun v hv => by
      have hp := one_third_int_or_iff.mp hv.1
      have hp' : a + c * v ^ 2 ∈ Complex.slitPlane := by
        rcases hp with hs | ⟨_, n, hn⟩
        · exact hs
        · exact (one_third_int_or_iff (Q := fun _ => True) (p := False)).mp (.inl ⟨n, hn, trivial⟩) |>.elim
      rw [hQ] at hp'
      have hs := complex_split_one_sub_sq_third ((quadratic_cube_root_positive_scale ha.1 ha.2).1.mp hp')
      exact ⟨hs.1, hs.2.1⟩
    have e1 (v : ℂ) : 1 + -1 * 3 * h * v * g⁻¹ = 1 - U v := by dsimp only [U,k]; ring
    have e2 (v : ℂ) : 1 + 3 * h * v * g⁻¹ = 1 + U v := by dsimp only [U,k]; ring
    have twice {w : ℂ} : w ^ (2 * 3⁻¹ : ℂ) = (w ^ (1 * 3⁻¹ : ℂ)) ^ 2 := by rw [← Complex.cpow_nat_mul]; norm_num
    have hs := quadratic_cube_root_complex_cuts_vary (t := t) (z := 0) B3 D0 k0
      (by simpa [U] using hdom.mono (fun _ hv => hv.1)) (by simpa [U] using hdom.mono (fun _ hv => hv.2))
    have powC (u p : ℂ) : (PowerExtension.complexWithHeads E).pow u p = u ^ p := rfl
    have rootC : (FieldInterpretation.complex.withHeadInterpretation E).root 3 2 = D := rfl
    have B0 : B ≠ 0 := by intro hb; norm_num [hb] at B3
    have b2 : B ^ 2 = 2 * B⁻¹ := by field_simp [B0]; exact B3
    obtain rfl | rfl | rfl := he
    · constructor
      · filter_upwards [hdom] with v ⟨hu, hv⟩
        slope_values [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
        rw [hgv, hhv, e1, e2, rootC, powC]
        have hs : (1 + U v) ^ (1 * 3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))
        exact ⟨⟨dD, D0⟩, ⟨.inr (.inl bcut), g0, .inr (.inl hu)⟩,
          ⟨dD, g0, .inr (.inl hv)⟩, mul_ne_zero D0 hs⟩
      · refine hs.2.congr fun v => ?_
        slope_values [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
        simp only [hgv, hhv, e1, e2, rootC, powC, twice, zero_add, one_mul, mul_inv_rev]
        dsimp only [U]
        rw [show (2 : ℂ) ^ (3⁻¹ : ℂ) = B by simp [B], b2]
        ring
    · refine ⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_of_quadratic (a := d) (b := 0) f0 fun v => ?_⟩ <;>
        slope_values [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
      rw [hdv, hfv, zero_mul, add_zero]
    · constructor
      · filter_upwards [hdom] with v ⟨hu, hv⟩
        slope_values [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
        rw [hgv, hhv, e1, e2]
        exact ⟨⟨g0, .inr (.inl hu)⟩, .inr (.inl bcut), g0, .inr (.inl hv)⟩
      · refine hs.1.congr fun v => ?_
        slope_values [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
        simp only [hgv, hhv, e1, e2, powC, twice, U, zero_add, B]
  · intro E _ env hc t hF hcuts
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm,
      quadraticCubeRootCuts, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF hcuts ⊢
    read_rule at hc hF hcuts ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" = h at hc hF hcuts ⊢
    have pr (u p : ℂ) : (powerAwayFromLogCut E).pow u p = u ^ p := rfl
    have L := InterpretationLaws.complex_away_from_log_cut E
    have p13 (u : ℂ) : (powerAwayFromLogCut E).powDefined u (1 * 3⁻¹) ↔ u ∈ Complex.slitPlane := by
      change (u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ n : ℤ, (1 * 3⁻¹ : ℂ) = n) ↔ _
      constructor
      · rintro (h | ⟨_, n, hn⟩)
        · exact h
        · exact (one_third_int_or_iff (Q := fun _ => True) (p := False)).mp (.inl ⟨n, hn, trivial⟩) |>.elim
      · exact Or.inl
    have p23 (u : ℂ) : (powerAwayFromLogCut E).powDefined u (2 * 3⁻¹) ↔ u ∈ Complex.slitPlane := by
      change (u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ n : ℤ, (2 * 3⁻¹ : ℂ) = n) ↔ _
      constructor
      · rintro (h | ⟨_, n, hn⟩)
        · exact h
        · exact (or_iff_of_two_thirds_not_int (Q := fun _ => True) (p := False)).mp (.inl ⟨n, hn, trivial⟩) |>.elim
      · exact Or.inl
    have ar (u : ℂ) : (complexAwayFromLogCut E).arctanDefined u ↔ 1 + u ^ 2 ∈ Complex.slitPlane := Iff.rfl
    have ln (u : ℂ) : (complexAwayFromLogCut E).ln u = Complex.log u := rfl
    have ld (u : ℂ) : (complexAwayFromLogCut E).lnDefined u ↔ u ∈ Complex.slitPlane := Iff.rfl
    have lt (u : ℂ) : (complexAwayFromLogCut E).lt 0 u ↔ u.im = 0 ∧ 0 < u.re := by
      change (0 : ℂ).im = 0 ∧ u.im = 0 ∧ (0 : ℂ).re < u.re ↔ _
      simp
    have root (u : ℂ) : (complexAwayFromLogCut E).root u 2 = ComplexFunctions.sqrt u := rfl
    have rd : (complexAwayFromLogCut E).rootDefined 3 2 :=
      ((InterpretationLaws.complex_away_from_log_cut E).root_of_pos 3 (lt _ |>.mpr (by norm_num))).1
    simp only [pr, Complex.cpow_neg, Complex.cpow_one, Complex.cpow_ofNat] at hc hF hcuts ⊢
    simp only [L.pow_two_defined, L.pow_neg_one_defined] at hc hF ⊢
    simp only [exists_toInt?_iff, one_third_int_or_iff,
      or_iff_of_two_thirds_not_int, inv_three_int_or_iff, ar, ln, ld, lt, root,
      rd, true_and, and_true, neg_one_mul, p13, p23, show (3 : ℂ) ≠ 0 by norm_num] at hc hF hcuts ⊢
    have d3 : (∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True)) ∨ (powerAwayFromLogCut E).powDefined 3 (-1) := .inl ⟨-1, by norm_num, fun _ => trivial⟩
    simp only [d3, true_and] at hF ⊢
    obtain ⟨hcd, hcg, a0, g0, h0, c0, d0, f0⟩ := hc
    let k := 3 * h * g⁻¹
    let U (v : ℂ) := k * v
    let J := d * 3⁻¹
    let A := a ^ (1 * 3⁻¹ : ℂ)
    let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
    let D : ℂ := ComplexFunctions.sqrt 3
    let R (w : ℂ) := (1 - w) ^ (1 * 3⁻¹ : ℂ)
    let S (w : ℂ) := (1 + w) ^ (1 * 3⁻¹ : ℂ)
    have aS : a ∈ Complex.slitPlane := .inl a0.2
    have an : a ≠ 0 := Complex.slitPlane_ne_zero aS
    have B0 : B ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
    have A0 : A ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl an)
    have D0 : D ≠ 0 := by rw [show D = ComplexFunctions.sqrt 3 from rfl, complex_sqrt_three]; exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 3)
    have J0 : J ≠ 0 := mul_ne_zero d0 (by norm_num)
    have k0 : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) (inv_ne_zero g0)
    have kg : k * g = 3 * h := by dsimp only [k]; field_simp
    have ka : c = -a * k ^ 2 := by
      dsimp only [k]
      field_simp
      linear_combination hcg
    have kf : f = J * k ^ 2 := by
      apply (mul_left_cancel₀ an)
      rw [ka] at hcd
      dsimp only [J]
      linear_combination hcd / 3
    have hQ (v : ℂ) : a + c * v ^ 2 = a * ((1 - U v) * (1 + U v)) := by rw [ka]; dsimp only [U]; ring
    have hJ (v : ℂ) : d + f * v ^ 2 = J * (3 + U v ^ 2) := by rw [kf]; dsimp only [U, J]; ring
    have hG (v : ℂ) : g + h * v = g * 3⁻¹ * (3 + U v) := by dsimp only [U]; linear_combination -(v / 3) * kg
    have hdom : ∀ᶠ v in 𝓝 t, 1 - U v ∈ Complex.slitPlane ∧ 1 + U v ∈ Complex.slitPlane := hF.mono fun v hv => by
      have hp : a + c * v ^ 2 ∈ Complex.slitPlane := hv.1
      rw [hQ] at hp
      have hprod := (quadratic_cube_root_positive_scale a0.1 a0.2).1.mp hp
      rw [show (1 - U v) * (1 + U v) = 1 - U v ^ 2 by ring] at hprod
      have hs := complex_split_one_sub_sq_third hprod
      exact ⟨hs.1, hs.2.1⟩
    have twice {w : ℂ} : w ^ (2 * 3⁻¹ : ℂ) = (w ^ (1 * 3⁻¹ : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    have rb5 : (2 : ℂ) ^ (5 * 3⁻¹ : ℂ) = 2 * B ^ 2 := by
      rw [show (5 * 3⁻¹ : ℂ) = 1 + 2 * 3⁻¹ by norm_num, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one, twice]
    have db5 : (powerAwayFromLogCut E).powDefined 2 (5 * 3⁻¹) := .inl (by norm_num [Complex.mem_slitPlane_iff])
    have bcut : (2 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    have e1 (v : ℂ) : 1 + -3 * h * v * g⁻¹ = 1 - U v := by dsimp only [U,k]; ring
    have e2 (v : ℂ) : 1 + 3 * h * v * g⁻¹ = 1 + U v := by dsimp only [U,k]; ring
    have dU : HasDerivAt U k t := by simpa [U] using (hasDerivAt_id' t).const_mul k
    let κ := h * (B ^ 2 * A * f)⁻¹
    obtain ⟨hu, hv⟩ := hdom.self_of_nhds
    obtain ⟨hz, hlog₁, hw⟩ := hcuts.self_of_nhds
    rw [e1, e2, twice (w := 2), twice (w := 1 - U t), one_mul] at hz
    rw [hJ] at hlog₁
    rw [e1, e2, twice] at hw
    have dprim := (((hasDerivAt_complex_quadratic_cube_root_arctan_log E hu hv hlog₁ hw hz).comp t dU).const_mul κ)
    refine ⟨?_, (dprim.congr_deriv ?_).congr_of_eventuallyEq ?_⟩
    · filter_upwards [hdom, hcuts] with v ⟨hu, hv⟩ ⟨hz, hlog₁, hw⟩
      have s0 : S (U v) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))
      simp only [e1, e2, twice, one_mul] at hw hz
      simp only [D, B, A, S, one_mul] at D0 B0 A0 s0
      simp only [e1, e2, twice, rb5, B, one_mul, hu, hv, aS, bcut, D0, g0, f0, B0, A0, s0,
        pow_ne_zero 2 B0, hlog₁, hw, hz, db5, mul_ne_zero_iff, and_true, true_and, or_true,
        not_false_eq_true, show (2 : ℂ) ≠ 0 by norm_num]
      repeat' first | assumption | constructor | exact pow_ne_zero 2 B0 | norm_num
    · have hsource : a + c * t ^ 2 ∈ Complex.slitPlane := hF.self_of_nhds.1
      rw [hQ] at hsource
      have hprod := (quadratic_cube_root_positive_scale a0.1 a0.2).1.mp hsource
      have he : (1 - U t) * (1 + U t) = 1 - U t ^ 2 := by ring
      rw [he] at hprod
      have hsplit := (complex_split_one_sub_sq_third hprod).2.2
      have rS : (a + c * t ^ 2) ^ (1 * 3⁻¹ : ℂ) = A * (R (U t) * S (U t)) := by
        rw [hQ, (quadratic_cube_root_positive_scale a0.1 a0.2).2, he, hsplit]
      rw [hJ, hG, rS]
      have r0 : R (U t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
      have s0 : S (U t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))
      have q0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hlog₁)
      change κ * (B ^ 2 * (3 + U t) * (R (U t) * S (U t) * (3 + U t ^ 2))⁻¹ * k) =
        g * 3⁻¹ * (3 + U t) * (A * (R (U t) * S (U t)) * (J * (3 + U t ^ 2)))⁻¹
      dsimp only [κ]
      field_simp [B0, A0, f0, J0, r0, s0, q0]
      linear_combination -(3 + U t) * g * kf - (3 + U t) * J * k * kg
    · filter_upwards [hdom] with v ⟨hu, hv⟩
      simp only [e1, e2, twice, rb5, hJ, one_mul, Function.comp_apply, ← show B = (2 : ℂ) ^ (1 * 3⁻¹ : ℂ) by rfl,
        ← show D = ComplexFunctions.sqrt 3 by rfl]
      dsimp only [κ, R, S, A, B]
      field_simp [B0, A0, f0]
      ring


private def quadraticBinomialComplexSample : String → ℂ
  | "a" | "f" | "h" => 1
  | "c" => -1
  | "d" | "g" => 3
  | _ => 0

/-- At `x = 0`, with `a = f = h = 1`, `d = g = 3`, and `c = -1`, the source is nonzero and all three cut tests pass. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts_applies_complex :
    let r := rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ),
      let I := FieldInterpretation.complex.withHeadInterpretation E
      let P := PowerExtension.complexWithHeads E
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
        DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
        evalWithPowers I P env r.body ≠ 0 := by
  refine ⟨HeadInterpretation.none, quadraticBinomialComplexSample, ?_, ?_, ?_⟩
  · simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [quadraticBinomialComplexSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, intValue?_eq_some_iff]
  · apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
    refine ⟨?_, ?_⟩
    · simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
      read_rule
      norm_num [quadraticBinomialComplexSample, PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
    · intro e he
      simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, quadraticCubeRootCuts,
        List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain rfl | rfl | rfl := he <;>
        norm_num [DefinedWithPowers, evalWithPowers, quadraticBinomialComplexSample, PowerExtension.complexWithHeads,
          Complex.cpow_ofNat, Complex.cpow_neg, Complex.mem_slitPlane_iff]
      · have dD := ((InterpretationLaws.complexWithHeads HeadInterpretation.none).root_of_pos 3
          (by change (0 : ℂ).im = 0 ∧ (3 : ℂ).im = 0 ∧ (0 : ℂ).re < (3 : ℂ).re; norm_num)).1
        have eqD : (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none).root 3 2 = (Real.sqrt 3 : ℂ) :=
          complex_sqrt_three
        have eqB : (2 : ℂ) ^ (2 / 3 : ℂ) = (↑((2 : ℝ) ^ (2 / 3 : ℝ)) : ℂ) := by
          rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
        have hd : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
        rw [eqD, eqB, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.ofReal_re]
        exact ⟨⟨dD, .inl (by exact_mod_cast hd.ne')⟩, .inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))⟩
      · have eqB : (2 : ℂ) ^ (1 / 3 : ℂ) = (↑((2 : ℝ) ^ (1 / 3 : ℝ)) : ℂ) := by
          rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
        rw [eqB, Complex.ofReal_re]
        exact .inl (by positivity)
  · simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    norm_num [quadraticBinomialComplexSample, PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg]

/-- The printed closed form, with the cuts of the two logarithms and arctangent left out. -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm with
    id := "integration.rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts"
    offCutComplex := quadraticCubeRootCuts rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result }

/-- No additional semantic heads. -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

set_option maxHeartbeats 300000 in
/-- The printed formula holds away from the principal cuts of its two logarithms and arctangent. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts_holds_complex :
    rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts.heads .complex := by
  apply holdsForAllExponentsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts.heads])
  · intro E _
    apply branchCutsAreThin_of_varying_bases
    intro env hc t _ hF e he
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm,
      quadraticCubeRootCuts, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm] at hc hF
    slope_values [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm] at hc hF
    generalize env "a" = a, hbv : env "b" = b, hcv : env "c" = c, hdv : env "d" = d, hev : env "e" = e, hfv : env "f" = f, hgv : env "g" = g, hhv : env "h" = h at hc hF
    obtain ⟨hce, hcd, hcg, ⟨T20, hK⟩, h0, b0, c0, e0, f0⟩ := hc
    let T := 2 * c * g + -1 * b * h
    let K := -9 * c * h ^ 2 * (T ^ 2)⁻¹
    let M := a - b ^ 2 * (4 * c)⁻¹
    let l := 3 * h * T⁻¹
    let k := 2 * c * l
    let U (v : ℂ) := l * (b + 2 * c * v)
    let J := -(f * M * c⁻¹)
    let A := M ^ (1 * 3⁻¹ : ℂ)
    let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
    let C := K ^ (1 * 3⁻¹ : ℂ)
    let D : ℂ := ComplexFunctions.sqrt 3
    let R (w : ℂ) := (1 - w) ^ (1 * 3⁻¹ : ℂ)
    let S (w : ℂ) := (1 + w) ^ (1 * 3⁻¹ : ℂ)
    have T0 : T ≠ 0 := fun ht => T20 (by change T ^ 2 = 0; rw [ht]; norm_num)
    have hKre : K.im = 0 ∧ (0 : ℝ) < K.re := ⟨hK.2.1, hK.2.2⟩
    have Kpos : K ∈ Complex.slitPlane := .inl hKre.2
    have hT : T ^ 2 = 9 * h ^ 2 * (b ^ 2 - 4 * a * c) := by
      dsimp only [T]
      linear_combination 4 * hcg
    have hMK : M * K = 4⁻¹ := by
      dsimp only [M, K]
      field_simp [c0, T0]
      linear_combination -hT
    have K0 : K ≠ 0 := Complex.slitPlane_ne_zero Kpos
    have hMr : M = (4⁻¹ : ℂ) * K⁻¹ := (eq_mul_inv_iff_mul_eq₀ K0).2 hMK
    have eqK : K = (K.re : ℂ) := Complex.ext rfl (by simpa using hKre.1)
    have eqM : M = (↑((4 : ℝ)⁻¹ * K.re⁻¹) : ℂ) := by rw [hMr, eqK]; push_cast; norm_num
    have Mpos : (0 : ℝ) < (4 : ℝ)⁻¹ * K.re⁻¹ := by
      have hp := hKre.2
      positivity
    have ha : M.im = 0 ∧ (0 : ℝ) < M.re := by rw [eqM]; simpa using Mpos
    have hMl : M * l ^ 2 = -(4 * c)⁻¹ := by
      dsimp only [l, K] at hMK ⊢
      field_simp [c0, T0] at hMK ⊢
      linear_combination -hMK
    have hJ (v : ℂ) : d + e * v + f * v ^ 2 = J * (3 + U v ^ 2) := by
      have eil : e * c = b * f := by linear_combination hce
      have JD : J * l ^ 2 = f * (4 * c ^ 2)⁻¹ := by
        dsimp only [J]
        calc
          _ = -f * (M * l ^ 2) * c⁻¹ := by ring
          _ = _ := by rw [hMl]; field_simp [c0]
      dsimp only [U]
      rw [mul_pow, show J * (3 + l ^ 2 * (b + 2 * c * v) ^ 2) = 3 * J + (J * l ^ 2) * (b + 2 * c * v) ^ 2 by ring, JD]
      dsimp only [J, M]
      field_simp [c0]
      linear_combination 4 * hcd + 4 * c * v * eil
    have hQ (v : ℂ) : a + b * v + c * v ^ 2 = M * ((1 - U v) * (1 + U v)) := by
      rw [show (1 - U v) * (1 + U v) = 1 - U v ^ 2 by ring]
      dsimp only [U]
      rw [mul_pow, mul_sub, mul_one, ← mul_assoc, hMl]
      dsimp only [M]
      field_simp [c0]
      ring
    have gU (v : ℂ) : (g + h * v) * k = h * (3 + U v) := by
      dsimp only [k, l, U]
      field_simp [T0]
      dsimp only [T]
      ring
    have fk : J * k ^ 2 = f := by
      dsimp only [J, k]
      calc
        _ = -(f * c⁻¹ * (2 * c) ^ 2) * (M * l ^ 2) := by ring
        _ = _ := by rw [hMl]; field_simp [c0]; norm_num
    have k0 : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (mul_ne_zero (mul_ne_zero (by norm_num) h0) (inv_ne_zero T0))
    have J0 : J ≠ 0 := fun j => f0 (by rw [← fk, j, zero_mul])
    have D0 : D ≠ 0 := by dsimp only [D]; rw [complex_sqrt_three]; exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 3)
    have zdef (v : ℂ) : U v = l * b + k * v := by dsimp only [U,l]; ring
    have B3 : B ^ 3 = 2 := by dsimp only [B]; rw [← Complex.cpow_nat_mul]; norm_num
    have L := InterpretationLaws.complexWithHeads E
    have dD := (L.root_of_pos 3 (by change (0 : ℂ).im = 0 ∧ (3 : ℂ).im = 0 ∧ (0 : ℂ).re < (3 : ℂ).re; norm_num)).1
    have bcut : (2 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    have hdom : ∀ᶠ v in 𝓝 t, 1 - U v ∈ Complex.slitPlane ∧ 1 + U v ∈ Complex.slitPlane := hF.mono fun v hv => by
      have hp := one_third_int_or_iff.mp hv.1
      have hp' : a + b * v + c * v ^ 2 ∈ Complex.slitPlane := by
        rcases hp with hs | ⟨_, n, hn⟩
        · exact hs
        · exact (one_third_int_or_iff (Q := fun _ => True) (p := False)).mp (.inl ⟨n, hn, trivial⟩) |>.elim
      rw [hQ] at hp'
      rw [show (1 - U v) * (1 + U v) = 1 - U v ^ 2 by ring] at hp'
      have hs := complex_split_one_sub_sq_third ((quadratic_cube_root_positive_scale ha.1 ha.2).1.mp hp')
      exact ⟨hs.1, hs.2.1⟩
    have e1 (v : ℂ) : 1 + -1 * 3 * h * (b + 2 * c * v) * T⁻¹ = 1 - U v := by dsimp only [U,l]; ring
    have e2 (v : ℂ) : 1 + 3 * h * (b + 2 * c * v) * T⁻¹ = 1 + U v := by dsimp only [U,l]; ring
    have twice {w : ℂ} : w ^ (2 * 3⁻¹ : ℂ) = (w ^ (1 * 3⁻¹ : ℂ)) ^ 2 := by rw [← Complex.cpow_nat_mul]; norm_num
    have hs := quadratic_cube_root_complex_cuts_vary (t := t) (z := l * b) B3 D0 k0
      (hdom.mono fun v hv => zdef v ▸ hv.1) (hdom.mono fun v hv => zdef v ▸ hv.2)
    have powC (u p : ℂ) : (PowerExtension.complexWithHeads E).pow u p = u ^ p := rfl
    have rootC : (FieldInterpretation.complex.withHeadInterpretation E).root 3 2 = D := rfl
    have B0 : B ≠ 0 := by intro hb; norm_num [hb] at B3
    have b2 : B ^ 2 = 2 * B⁻¹ := by field_simp [B0]; exact B3
    obtain rfl | rfl | rfl := he
    · constructor
      · filter_upwards [hdom] with v ⟨hu, hv⟩
        slope_values [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
        rw [hgv, hhv, hbv, hcv, ← show T = 2 * c * g + -1 * b * h by rfl, e1, e2, rootC, powC]
        have hs : (1 + U v) ^ (1 * 3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))
        exact ⟨⟨dD, D0⟩, ⟨.inr (.inl bcut), T0, .inr (.inl hu)⟩,
          ⟨dD, T0, .inr (.inl hv)⟩, mul_ne_zero D0 hs⟩
      · refine hs.2.congr fun v => ?_
        slope_values [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
        simp only [hgv, hhv, hbv, hcv, ← show T = 2 * c * g + -1 * b * h by rfl, e1, e2, rootC, powC, twice, zero_add, one_mul, mul_inv_rev]
        rw [← zdef]
        rw [show (2 : ℂ) ^ (3⁻¹ : ℂ) = B by simp [B], b2]
        ring
    · refine ⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_of_quadratic (a := d) (b := e) f0 fun v => ?_⟩ <;>
        slope_values [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
      rw [hdv, hev, hfv]
    · constructor
      · filter_upwards [hdom] with v ⟨hu, hv⟩
        slope_values [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
        rw [hgv, hhv, hbv, hcv, ← show T = 2 * c * g + -1 * b * h by rfl, e1, e2]
        exact ⟨⟨T0, .inr (.inl hu)⟩, .inr (.inl bcut), T0, .inr (.inl hv)⟩
      · refine hs.1.congr fun v => ?_
        slope_values [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
        simp only [hgv, hhv, hbv, hcv, ← show T = 2 * c * g + -1 * b * h by rfl, e1, e2, powC, twice, zdef, B]
  · intro E _ env hc t hF hcuts
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm,
      quadraticCubeRootCuts, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF hcuts ⊢
    read_rule at hc hF hcuts ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF hcuts ⊢
    have pr (u p : ℂ) : (powerAwayFromLogCut E).pow u p = u ^ p := rfl
    have L := InterpretationLaws.complex_away_from_log_cut E
    have p13 (u : ℂ) : (powerAwayFromLogCut E).powDefined u (1 * 3⁻¹) ↔ u ∈ Complex.slitPlane := by
      change (u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ n : ℤ, (1 * 3⁻¹ : ℂ) = n) ↔ _
      constructor
      · rintro (h | ⟨_, n, hn⟩)
        · exact h
        · exact (one_third_int_or_iff (Q := fun _ => True) (p := False)).mp (.inl ⟨n, hn, trivial⟩) |>.elim
      · exact Or.inl
    have p23 (u : ℂ) : (powerAwayFromLogCut E).powDefined u (2 * 3⁻¹) ↔ u ∈ Complex.slitPlane := by
      change (u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ n : ℤ, (2 * 3⁻¹ : ℂ) = n) ↔ _
      constructor
      · rintro (h | ⟨_, n, hn⟩)
        · exact h
        · exact (or_iff_of_two_thirds_not_int (Q := fun _ => True) (p := False)).mp (.inl ⟨n, hn, trivial⟩) |>.elim
      · exact Or.inl
    have ar (u : ℂ) : (complexAwayFromLogCut E).arctanDefined u ↔ 1 + u ^ 2 ∈ Complex.slitPlane := Iff.rfl
    have ln (u : ℂ) : (complexAwayFromLogCut E).ln u = Complex.log u := rfl
    have ld (u : ℂ) : (complexAwayFromLogCut E).lnDefined u ↔ u ∈ Complex.slitPlane := Iff.rfl
    have lt (u : ℂ) : (complexAwayFromLogCut E).lt 0 u ↔ u.im = 0 ∧ 0 < u.re := by
      change (0 : ℂ).im = 0 ∧ u.im = 0 ∧ (0 : ℂ).re < u.re ↔ _
      simp
    have root (u : ℂ) : (complexAwayFromLogCut E).root u 2 = ComplexFunctions.sqrt u := rfl
    have rd : (complexAwayFromLogCut E).rootDefined 3 2 :=
      ((InterpretationLaws.complex_away_from_log_cut E).root_of_pos 3 (lt _ |>.mpr (by norm_num))).1
    simp only [pr, Complex.cpow_neg, Complex.cpow_one, Complex.cpow_ofNat] at hc hF hcuts ⊢
    simp only [L.pow_two_defined, L.pow_neg_one_defined] at hc hF ⊢
    simp only [exists_toInt?_iff, one_third_int_or_iff,
      or_iff_of_two_thirds_not_int, inv_three_int_or_iff, ar, ln, ld, lt, root,
      rd, true_and, and_true, neg_one_mul, p13, p23, show (3 : ℂ) ≠ 0 by norm_num] at hc hF hcuts ⊢
    have d3 : (∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True)) ∨ (powerAwayFromLogCut E).powDefined 3 (-1) := .inl ⟨-1, by norm_num, fun _ => trivial⟩
    simp only [d3, true_and] at hF ⊢
    obtain ⟨hce, hcd, hcg, ⟨T20, hK⟩, h0, b0, c0, e0, f0⟩ := hc
    let T := 2 * c * g + -1 * b * h
    let K := -9 * c * h ^ 2 * (T ^ 2)⁻¹
    let M := a - b ^ 2 * (4 * c)⁻¹
    let l := 3 * h * T⁻¹
    let k := 2 * c * l
    let U (v : ℂ) := l * (b + 2 * c * v)
    let J := -(f * M * c⁻¹)
    let A := M ^ (1 * 3⁻¹ : ℂ)
    let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
    let C := K ^ (1 * 3⁻¹ : ℂ)
    let D : ℂ := ComplexFunctions.sqrt 3
    let R (w : ℂ) := (1 - w) ^ (1 * 3⁻¹ : ℂ)
    let S (w : ℂ) := (1 + w) ^ (1 * 3⁻¹ : ℂ)
    have T0 : T ≠ 0 := fun ht => T20 (by simpa only [T, neg_one_mul] using (show T ^ 2 = 0 by rw [ht]; norm_num))
    have hKre : K.im = 0 ∧ (0 : ℝ) < K.re := by simpa only [K, T, neg_one_mul] using hK
    have Kpos : K ∈ Complex.slitPlane := .inl hKre.2
    have hT : T ^ 2 = 9 * h ^ 2 * (b ^ 2 - 4 * a * c) := by
      dsimp only [T]
      linear_combination 4 * hcg
    have hMK : M * K = 4⁻¹ := by
      dsimp only [M, K]
      field_simp [c0, T0]
      linear_combination -hT
    have K0 : K ≠ 0 := Complex.slitPlane_ne_zero Kpos
    have hMr : M = (4⁻¹ : ℂ) * K⁻¹ := (eq_mul_inv_iff_mul_eq₀ K0).2 hMK
    have eqK : K = (K.re : ℂ) := Complex.ext rfl (by simpa using hKre.1)
    have eqM : M = (↑((4 : ℝ)⁻¹ * K.re⁻¹) : ℂ) := by rw [hMr, eqK]; push_cast; norm_num
    have Mpos : (0 : ℝ) < (4 : ℝ)⁻¹ * K.re⁻¹ := by
      have hp := hKre.2
      positivity
    have ha : M.im = 0 ∧ (0 : ℝ) < M.re := by rw [eqM]; simpa using Mpos
    have hMl : M * l ^ 2 = -(4 * c)⁻¹ := by
      dsimp only [l, K] at hMK ⊢
      field_simp [c0, T0] at hMK ⊢
      linear_combination -hMK
    have hJ (v : ℂ) : d + e * v + f * v ^ 2 = J * (3 + U v ^ 2) := by
      have eil : e * c = b * f := by linear_combination hce
      have JD : J * l ^ 2 = f * (4 * c ^ 2)⁻¹ := by
        dsimp only [J]
        calc
          _ = -f * (M * l ^ 2) * c⁻¹ := by ring
          _ = _ := by rw [hMl]; field_simp [c0]
      dsimp only [U]
      rw [mul_pow, show J * (3 + l ^ 2 * (b + 2 * c * v) ^ 2) = 3 * J + (J * l ^ 2) * (b + 2 * c * v) ^ 2 by ring, JD]
      dsimp only [J, M]
      field_simp [c0]
      linear_combination 4 * hcd + 4 * c * v * eil
    have hQ (v : ℂ) : a + b * v + c * v ^ 2 = M * ((1 - U v) * (1 + U v)) := by
      rw [show (1 - U v) * (1 + U v) = 1 - U v ^ 2 by ring]
      dsimp only [U]
      rw [mul_pow, mul_sub, mul_one, ← mul_assoc, hMl]
      dsimp only [M]
      field_simp [c0]
      ring
    have gU (v : ℂ) : (g + h * v) * k = h * (3 + U v) := by
      dsimp only [k, l, U]
      field_simp [T0]
      dsimp only [T]
      ring
    have fk : J * k ^ 2 = f := by
      dsimp only [J, k]
      calc
        _ = -(f * c⁻¹ * (2 * c) ^ 2) * (M * l ^ 2) := by ring
        _ = _ := by rw [hMl]; field_simp [c0]; norm_num
    have k0 : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (mul_ne_zero (mul_ne_zero (by norm_num) h0) (inv_ne_zero T0))
    have J0 : J ≠ 0 := fun j => f0 (by rw [← fk, j, zero_mul])
    have D0 : D ≠ 0 := by dsimp only [D]; rw [complex_sqrt_three]; exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 3)
    have zdef (v : ℂ) : U v = l * b + k * v := by dsimp only [U,l]; ring
    have B0 : B ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
    have A0 : A ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero (.inl ha.2)))
    have C0 : C ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl K0)
    have hdom : ∀ᶠ v in 𝓝 t, 1 - U v ∈ Complex.slitPlane ∧ 1 + U v ∈ Complex.slitPlane := hF.mono fun v hv => by
      have hp : a + b * v + c * v ^ 2 ∈ Complex.slitPlane := hv.1
      rw [hQ] at hp
      have hprod := (quadratic_cube_root_positive_scale ha.1 ha.2).1.mp hp
      rw [show (1 - U v) * (1 + U v) = 1 - U v ^ 2 by ring] at hprod
      have hs := complex_split_one_sub_sq_third hprod
      exact ⟨hs.1, hs.2.1⟩
    have twice {w : ℂ} : w ^ (2 * 3⁻¹ : ℂ) = (w ^ (1 * 3⁻¹ : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    have bcut : (2 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    have e1 (v : ℂ) : 1 + -3 * h * (b + 2 * c * v) * T⁻¹ = 1 - U v := by dsimp only [U,l]; ring
    have e2 (v : ℂ) : 1 + 3 * h * (b + 2 * c * v) * T⁻¹ = 1 + U v := by dsimp only [U,l]; ring
    have dU : HasDerivAt U k t := by
      have d := ((((hasDerivAt_id' t).const_mul (2 * c)).const_add b).const_mul l)
      simpa [U, k, mul_comm] using d
    let κ := h * C * f⁻¹
    have eT : 2 * c * g + -b * h = T := by simp [T]
    obtain ⟨hu, hv⟩ := hdom.self_of_nhds
    obtain ⟨hz, hlog₁, hw⟩ := hcuts.self_of_nhds
    simp only [eT, e1, e2, twice] at hz hw
    rw [one_mul] at hz
    rw [hJ] at hlog₁
    have dprim := (((hasDerivAt_complex_quadratic_cube_root_arctan_log E (u := U t) (J := J) hu hv hlog₁ hw hz).comp t dU).const_mul κ)
    refine ⟨?_, (dprim.congr_deriv ?_).congr_of_eventuallyEq ?_⟩
    · filter_upwards [hdom, hcuts] with v ⟨hu, hv⟩ ⟨hz, hlog₁, hw⟩
      have s0 : S (U v) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))
      simp only [eT, ← show K = -9 * c * h ^ 2 * (T ^ 2)⁻¹ by rfl,
        e1, e2, twice, one_mul] at hz hw ⊢
      simp only [D, B, S, one_mul] at D0 B0 s0
      simp only [hu, hv, Kpos, bcut, D0, T0, f0, B0, s0, pow_ne_zero 2 B0, hlog₁, hw, hz,
        mul_ne_zero_iff, and_true, true_and, or_true, not_false_eq_true]
      repeat' first | assumption | exact pow_ne_zero 2 T0 | exact two_ne_zero | constructor
    · have hsource : a + b * t + c * t ^ 2 ∈ Complex.slitPlane := hF.self_of_nhds.1
      rw [hQ] at hsource
      have hprod := (quadratic_cube_root_positive_scale ha.1 ha.2).1.mp hsource
      have he : (1 - U t) * (1 + U t) = 1 - U t ^ 2 := by ring
      rw [he] at hprod
      have hsplit := (complex_split_one_sub_sq_third hprod).2.2
      have rS : (a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℂ) = A * (R (U t) * S (U t)) := by
        rw [hQ, (quadratic_cube_root_positive_scale ha.1 ha.2).2, he, hsplit]
      rw [hJ, rS]
      have r0 : R (U t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
      have s0 : S (U t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))
      have q0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hlog₁)
      change κ * (B ^ 2 * (3 + U t) * (R (U t) * S (U t) * (3 + U t ^ 2))⁻¹ * k) =
        (g + h * t) * (A * (R (U t) * S (U t)) * (J * (3 + U t ^ 2)))⁻¹
      have BA : C * B ^ 2 * A = 1 := by
        have eqC : C = (↑(K.re ^ (1 * 3⁻¹ : ℝ)) : ℂ) := by
          dsimp only [C]
          conv_lhs => rw [eqK]
          rw [Complex.ofReal_cpow hKre.2.le]; push_cast; rfl
        have eqA : A = (↑(((4 : ℝ)⁻¹ * K.re⁻¹) ^ (1 * 3⁻¹ : ℝ)) : ℂ) := by
          rw [show A = M ^ (1 * 3⁻¹ : ℂ) from rfl, eqM, Complex.ofReal_cpow Mpos.le]; push_cast; rfl
        have eqB : B = (↑((2 : ℝ) ^ (1 * 3⁻¹ : ℝ)) : ℂ) := by
          rw [show B = (2 : ℂ) ^ (1 * 3⁻¹ : ℂ) from rfl, ← Complex.ofReal_ofNat,
            Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
        rw [eqC, eqA, eqB, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        apply congrArg Complex.ofReal
        have hp := hKre.2
        apply (pow_left_inj₀ (by positivity) zero_le_one (by decide : 3 ≠ 0)).1
        rw [mul_pow, mul_pow, show ∀ u : ℝ, (u ^ 2) ^ 3 = (u ^ 3) ^ 2 by intro u; ring,
          (rpow_thirds hKre.2).1, (rpow_thirds Mpos).1, (rpow_thirds (by norm_num : (0 : ℝ) < 2)).1]
        field_simp [hKre.2.ne']; norm_num
      dsimp only [κ]
      field_simp [A0, f0, J0, r0, s0, q0]
      rw [← fk]
      linear_combination -(J * k) * gU t + (h * (3 + U t) * k * J) * BA
    · filter_upwards [hdom] with v ⟨hu, hv⟩
      simp only [eT, ← show K = -9 * c * h ^ 2 * (T ^ 2)⁻¹ by rfl,
        e1, e2, twice, hJ, one_mul, Function.comp_apply, ← show D = ComplexFunctions.sqrt 3 by rfl]
      dsimp only [κ, R, S, C, B, A]
      field_simp [f0]
      ring

private def quadraticTrinomialComplexSample : String → ℂ
  | "f" | "h" | "x" => 1
  | "c" => -1
  | "b" | "g" => 2
  | "d" => 4
  | "e" => -2
  | _ => 0

/-- At `x = 1`, with `a = 0`, `b = g = 2`, `c = -1`, `d = 4`, `e = -2`, and `f = h = 1`, the source is nonzero and all three cut tests pass. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts_applies_complex :
    let r := rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ),
      let I := FieldInterpretation.complex.withHeadInterpretation E
      let P := PowerExtension.complexWithHeads E
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
        DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
        evalWithPowers I P env r.body ≠ 0 := by
  refine ⟨HeadInterpretation.none, quadraticTrinomialComplexSample, ?_, ?_, ?_⟩
  · simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [quadraticTrinomialComplexSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, intValue?_eq_some_iff, Complex.cpow_neg, Complex.inv_im, Complex.inv_re, Complex.normSq_apply]
  · apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
    refine ⟨?_, ?_⟩
    · simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
      read_rule
      norm_num [quadraticTrinomialComplexSample, PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
    · intro e he
      simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, quadraticCubeRootCuts,
        List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain rfl | rfl | rfl := he <;>
        norm_num [DefinedWithPowers, evalWithPowers, quadraticTrinomialComplexSample, PowerExtension.complexWithHeads,
          Complex.cpow_ofNat, Complex.cpow_neg, Complex.mem_slitPlane_iff]
      · have dD := ((InterpretationLaws.complexWithHeads HeadInterpretation.none).root_of_pos 3
          (by change (0 : ℂ).im = 0 ∧ (3 : ℂ).im = 0 ∧ (0 : ℂ).re < (3 : ℂ).re; norm_num)).1
        have eqD : (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none).root 3 2 = (Real.sqrt 3 : ℂ) :=
          complex_sqrt_three
        have eqB : (2 : ℂ) ^ (2 / 3 : ℂ) = (↑((2 : ℝ) ^ (2 / 3 : ℝ)) : ℂ) := by
          rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
        have hd : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
        rw [eqD, eqB, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.ofReal_re]
        exact ⟨⟨dD, .inl (by exact_mod_cast hd.ne')⟩, .inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))⟩
      · have eqB : (2 : ℂ) ^ (1 / 3 : ℂ) = (↑((2 : ℝ) ^ (1 / 3 : ℝ)) : ℂ) := by
          rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
        rw [eqB, Complex.ofReal_re]
        exact .inl (by positivity)
  · simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    norm_num [quadraticTrinomialComplexSample, PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg]

/-- The two complex samples have the same normalized primitive, with the sign of the first logarithm argument selectable. -/
noncomputable def cubeRootQuadraticSamplePrimitive (E : HeadInterpretation ℂ) (J u : ℂ) : ℂ :=
  let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
  let D : ℂ := ComplexFunctions.sqrt 3
  let R := (1 - u) ^ (1 * 3⁻¹ : ℂ)
  let S := (1 + u) ^ (1 * 3⁻¹ : ℂ)
  let Z := D⁻¹ + -B ^ 2 * R ^ 2 * (D * S)⁻¹
  D * (complexAwayFromLogCut E).arctan Z +
    2⁻¹ * Complex.log (J * (3 + u ^ 2)) - (3 * 2⁻¹) * Complex.log (R ^ 2 + B * S)

private theorem cubeRootQuadraticSamplePrimitive_not_continuous (E : HeadInterpretation ℂ) :
    ¬ ContinuousAt (cubeRootQuadraticSamplePrimitive E (-1)) 0 := by
  let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
  let D : ℂ := ComplexFunctions.sqrt 3
  have eqD : D = (Real.sqrt 3 : ℂ) := complex_sqrt_three
  have eqB : B = (↑((2 : ℝ) ^ (1 * 3⁻¹ : ℝ)) : ℂ) := by
    dsimp only [B]
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  have hpos : ContinuousAt (cubeRootQuadraticSamplePrimitive E 1) 0 := by
    refine (hasDerivAt_complex_quadratic_cube_root_arctan_log E (u := 0) (J := 1)
      (by norm_num [Complex.mem_slitPlane_iff]) (by norm_num [Complex.mem_slitPlane_iff])
      (by norm_num [Complex.mem_slitPlane_iff]) ?_ ?_).continuousAt
    · simp only [sub_zero, add_zero, Complex.one_cpow, one_pow, mul_one, show (2 : ℂ) ^ (1 * 3⁻¹ : ℂ) = B from rfl]
      exact .inl (by rw [Complex.add_re, eqB, Complex.ofReal_re, Complex.one_re]; positivity)
    · simp only [sub_zero, add_zero, Complex.one_cpow, one_pow, mul_one]
      change (1 + (D⁻¹ + -B ^ 2 * D⁻¹) ^ 2) ∈ Complex.slitPlane
      refine .inl ?_
      rw [eqD, eqB, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.add_re,
        Complex.one_re, Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hlog : ContinuousAt (fun u : ℂ => Complex.log (3 + u ^ 2)) 0 := by
    have hq : ContinuousAt (fun u : ℂ => 3 + u ^ 2) 0 := by fun_prop
    have hd : ContinuousAt Complex.log ((fun u : ℂ => 3 + u ^ 2) 0) :=
      (Complex.hasDerivAt_log (by norm_num [Complex.mem_slitPlane_iff])).continuousAt
    exact hd.comp (f := fun u : ℂ => 3 + u ^ 2) (x := 0) hq
  intro h
  have he (u : ℂ) : Complex.log (-3 - u ^ 2) =
      2 * (cubeRootQuadraticSamplePrimitive E (-1) u - cubeRootQuadraticSamplePrimitive E 1 u) + Complex.log (3 + u ^ 2) := by
    simp only [cubeRootQuadraticSamplePrimitive, neg_one_mul, one_mul, neg_add_rev]
    rw [show -3 - u ^ 2 = -(u ^ 2) + -3 by ring]
    ring
  exact not_continuousAt_log_negative_three_sub_sq
    (((h.sub hpos).const_mul 2).add hlog |>.congr (.of_forall fun u => (he u).symm))

private def quadraticCubeRootComplexCounterexample021 : String → ℂ
  | "a" | "h" => 1
  | "c" | "f" => -1
  | "d" => -3
  | "g" => 3
  | _ => 0

/-- At the center `x = 0` the integrand is regular, but the printed first
logarithm has argument `-3 - (x - 0)²` and jumps across its principal cut. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.heads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env := quadraticCubeRootComplexCounterexample021
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample021, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,
      intValue?_eq_some_iff]
  have hU : ∀ᶠ x in 𝓝 (0 : ℂ), 1 - (x - 0) ^ 2 ∈ Complex.slitPlane := by
    have hq : ContinuousAt (fun x : ℂ => 1 - (x - 0) ^ 2) 0 := by fun_prop
    exact hq.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hV : ∀ᶠ x in 𝓝 (0 : ℂ), -3 - (x - 0) ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℂ => -3 - (x - 0) ^ 2) 0 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    simp only [L.pow_two_defined, env, quadraticCubeRootComplexCounterexample021, true_and, and_true]
    have p3 : P.pow 3 (-1) = 3⁻¹ := by simpa using L.pow.pow_int (3 : ℂ) (-1)
    have p2 (x : ℂ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
    simp only [p2, p3]
    have ds : P.powDefined (1 - (x - 0) ^ 2) (1 * 3⁻¹) := .inl hu
    have di : ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1)) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    have eU : (1 + -1 * x ^ 2 : ℂ) = 1 - (x - 0) ^ 2 := by ring
    have eV : (-3 + -1 * x ^ 2 : ℂ) = -3 - (x - 0) ^ 2 := by ring
    simp only [show quadraticCubeRootComplexCounterexample021 "a" = (1 : ℂ) from rfl, eU, eV]
    exact ⟨⟨di, .inr ds⟩, (L.pow_neg_one_defined _).2 (mul_ne_zero (L.alg.ne_zero _ _ ds) hv)⟩
  have bad := (h.2 E hE env hc 0 hF).2.continuousAt
  have hshift : ContinuousAt (fun u : ℂ => evalWithPowers I P (Function.update env "x" (0 + u)) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result) 0 := by
    have hs : ContinuousAt (fun u : ℂ => 0 + u) 0 := by fun_prop
    have hc' : ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result)
        ((fun u : ℂ => 0 + u) 0) := by
      change ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result) 0 at bad
      simpa using bad
    exact hc'.comp (f := fun u : ℂ => 0 + u) (x := 0) hs
  let μ : ℂ := -(((2 : ℂ) ^ (1 * 3⁻¹ : ℂ)) ^ 2)⁻¹
  have he (u : ℂ) : evalWithPowers I P (Function.update env "x" (0 + u)) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result =
      μ * cubeRootQuadraticSamplePrimitive E (-1) u := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample021, μ, cubeRootQuadraticSamplePrimitive, P, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one]
    have rt : I.root 3 2 = ComplexFunctions.sqrt 3 := rfl
    have atn (z : ℂ) : I.arctan z = (complexAwayFromLogCut E).arctan z := rfl
    have ln (z : ℂ) : I.ln z = Complex.log z := rfl
    have twice (w : ℂ) : w ^ (2 / 3 : ℂ) = (w ^ (1 / 3 : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    simp only [rt, atn, ln, twice]
    rw [show (5 / 3 : ℂ) = 1 + 2 / 3 by norm_num, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, twice]
    simp only [mul_inv_rev]
    ring
  have hμ : μ ≠ 0 := by
    dsimp only [μ]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))))
  apply cubeRootQuadraticSamplePrimitive_not_continuous E
  refine (hshift.const_mul μ⁻¹).congr (.of_forall fun u => ?_)
  dsimp only
  rw [he, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.heads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env := quadraticCubeRootComplexCounterexample021
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample021, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,
      intValue?_eq_some_iff]
  have hU : ∀ᶠ x in 𝓝 (0 : ℂ), 1 - (x - 0) ^ 2 ∈ Complex.slitPlane := by
    have hq : ContinuousAt (fun x : ℂ => 1 - (x - 0) ^ 2) 0 := by fun_prop
    exact hq.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hV : ∀ᶠ x in 𝓝 (0 : ℂ), -3 - (x - 0) ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℂ => -3 - (x - 0) ^ 2) 0 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    simp only [L.pow_two_defined, env, quadraticCubeRootComplexCounterexample021, true_and, and_true]
    have p3 : P.pow 3 (-1) = 3⁻¹ := by simpa using L.pow.pow_int (3 : ℂ) (-1)
    have p2 (x : ℂ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
    simp only [p2, p3]
    have ds : P.powDefined (1 - (x - 0) ^ 2) (1 * 3⁻¹) := .inl hu
    have di : ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1)) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    have eU : (1 + -1 * x ^ 2 : ℂ) = 1 - (x - 0) ^ 2 := by ring
    have eV : (-3 + -1 * x ^ 2 : ℂ) = -3 - (x - 0) ^ 2 := by ring
    simp only [show quadraticCubeRootComplexCounterexample021 "a" = (1 : ℂ) from rfl, eU, eV]
    exact ⟨⟨di, .inr ds⟩, (L.pow_neg_one_defined _).2 (mul_ne_zero (L.alg.ne_zero _ _ ds) hv)⟩
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE env (by constants_off_cuts [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, env, quadraticCubeRootComplexCounterexample021]) hc 0 hF).2.continuousAt
  have hshift : ContinuousAt (fun u : ℂ => evalWithPowers I P (Function.update env "x" (0 + u)) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result) 0 := by
    have hs : ContinuousAt (fun u : ℂ => 0 + u) 0 := by fun_prop
    have hc' : ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result)
        ((fun u : ℂ => 0 + u) 0) := by
      change ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result) 0 at bad
      simpa using bad
    exact hc'.comp (f := fun u : ℂ => 0 + u) (x := 0) hs
  let μ : ℂ := -(((2 : ℂ) ^ (1 * 3⁻¹ : ℂ)) ^ 2)⁻¹
  have he (u : ℂ) : evalWithPowers I P (Function.update env "x" (0 + u)) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.result =
      μ * cubeRootQuadraticSamplePrimitive E (-1) u := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample021, μ, cubeRootQuadraticSamplePrimitive, P, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one]
    have rt : I.root 3 2 = ComplexFunctions.sqrt 3 := rfl
    have atn (z : ℂ) : I.arctan z = (complexAwayFromLogCut E).arctan z := rfl
    have ln (z : ℂ) : I.ln z = Complex.log z := rfl
    have twice (w : ℂ) : w ^ (2 / 3 : ℂ) = (w ^ (1 / 3 : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    simp only [rt, atn, ln, twice]
    rw [show (5 / 3 : ℂ) = 1 + 2 / 3 by norm_num, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, twice]
    simp only [mul_inv_rev]
    ring
  have hμ : μ ≠ 0 := by
    dsimp only [μ]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))))
  apply cubeRootQuadraticSamplePrimitive_not_continuous E
  refine (hshift.const_mul μ⁻¹).congr (.of_forall fun u => ?_)
  dsimp only
  rw [he, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

private def quadraticCubeRootComplexCounterexample053 : String → ℂ
  | "a" => 0
  | "b" | "e" | "g" => 2
  | "c" | "f" => -1
  | "d" => -4
  | "h" => 1
  | _ => 0

/-- At the center `x = 1` the integrand is regular, but the printed first
logarithm has argument `-3 - (x - 1)²` and jumps across its principal cut. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.heads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env := quadraticCubeRootComplexCounterexample053
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample053, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,
      intValue?_eq_some_iff]
  have hU : ∀ᶠ x in 𝓝 (1 : ℂ), 1 - (x - 1) ^ 2 ∈ Complex.slitPlane := by
    have hq : ContinuousAt (fun x : ℂ => 1 - (x - 1) ^ 2) 1 := by fun_prop
    exact hq.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hV : ∀ᶠ x in 𝓝 (1 : ℂ), -3 - (x - 1) ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℂ => -3 - (x - 1) ^ 2) 1 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.body := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    simp only [L.pow_two_defined, env, quadraticCubeRootComplexCounterexample053, true_and, and_true]
    have p3 : P.pow 3 (-1) = 3⁻¹ := by simpa using L.pow.pow_int (3 : ℂ) (-1)
    have p2 (x : ℂ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
    simp only [p2, p3]
    have ds : P.powDefined (1 - (x - 1) ^ 2) (1 * 3⁻¹) := .inl hu
    have di : ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1)) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    have eU : (0 + 2 * x + -1 * x ^ 2 : ℂ) = 1 - (x - 1) ^ 2 := by ring
    have eV : (-4 + 2 * x + -1 * x ^ 2 : ℂ) = -3 - (x - 1) ^ 2 := by ring
    simp only [show quadraticCubeRootComplexCounterexample053 "a" = (0 : ℂ) from rfl, eU, eV]
    exact ⟨⟨di, .inr ds⟩, (L.pow_neg_one_defined _).2 (mul_ne_zero (L.alg.ne_zero _ _ ds) hv)⟩
  have bad := (h.2 E hE env hc 1 hF).2.continuousAt
  have hshift : ContinuousAt (fun u : ℂ => evalWithPowers I P (Function.update env "x" (1 + u)) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result) 0 := by
    have hs : ContinuousAt (fun u : ℂ => 1 + u) 0 := by fun_prop
    have hc' : ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result)
        ((fun u : ℂ => 1 + u) 0) := by
      change ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result) 1 at bad
      simpa using bad
    exact hc'.comp (f := fun u : ℂ => 1 + u) (x := 0) hs
  let μ : ℂ := -((9 : ℂ) * 36⁻¹) ^ (1 * 3⁻¹ : ℂ)
  have he (u : ℂ) : evalWithPowers I P (Function.update env "x" (1 + u)) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result =
      μ * cubeRootQuadraticSamplePrimitive E (-1) u := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample053, μ, cubeRootQuadraticSamplePrimitive, P, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one]
    have rt : I.root 3 2 = ComplexFunctions.sqrt 3 := rfl
    have atn (z : ℂ) : I.arctan z = (complexAwayFromLogCut E).arctan z := rfl
    have ln (z : ℂ) : I.ln z = Complex.log z := rfl
    have twice (w : ℂ) : w ^ (2 / 3 : ℂ) = (w ^ (1 / 3 : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    simp only [rt, atn, ln, twice]
    ring_nf
  have hμ : μ ≠ 0 := by
    dsimp only [μ]
    exact neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))
  apply cubeRootQuadraticSamplePrimitive_not_continuous E
  refine (hshift.const_mul μ⁻¹).congr (.of_forall fun u => ?_)
  dsimp only
  rw [he, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.heads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env := quadraticCubeRootComplexCounterexample053
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample053, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,
      intValue?_eq_some_iff]
  have hU : ∀ᶠ x in 𝓝 (1 : ℂ), 1 - (x - 1) ^ 2 ∈ Complex.slitPlane := by
    have hq : ContinuousAt (fun x : ℂ => 1 - (x - 1) ^ 2) 1 := by fun_prop
    exact hq.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hV : ∀ᶠ x in 𝓝 (1 : ℂ), -3 - (x - 1) ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℂ => -3 - (x - 1) ^ 2) 1 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.body := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    simp only [L.pow_two_defined, env, quadraticCubeRootComplexCounterexample053, true_and, and_true]
    have p3 : P.pow 3 (-1) = 3⁻¹ := by simpa using L.pow.pow_int (3 : ℂ) (-1)
    have p2 (x : ℂ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
    simp only [p2, p3]
    have ds : P.powDefined (1 - (x - 1) ^ 2) (1 * 3⁻¹) := .inl hu
    have di : ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1)) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    have eU : (0 + 2 * x + -1 * x ^ 2 : ℂ) = 1 - (x - 1) ^ 2 := by ring
    have eV : (-4 + 2 * x + -1 * x ^ 2 : ℂ) = -3 - (x - 1) ^ 2 := by ring
    simp only [show quadraticCubeRootComplexCounterexample053 "a" = (0 : ℂ) from rfl, eU, eV]
    exact ⟨⟨di, .inr ds⟩, (L.pow_neg_one_defined _).2 (mul_ne_zero (L.alg.ne_zero _ _ ds) hv)⟩
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE env (by constants_off_cuts [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, env, quadraticCubeRootComplexCounterexample053]) hc 1 hF).2.continuousAt
  have hshift : ContinuousAt (fun u : ℂ => evalWithPowers I P (Function.update env "x" (1 + u)) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result) 0 := by
    have hs : ContinuousAt (fun u : ℂ => 1 + u) 0 := by fun_prop
    have hc' : ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result)
        ((fun u : ℂ => 1 + u) 0) := by
      change ContinuousAt (fun x => evalWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result) 1 at bad
      simpa using bad
    exact hc'.comp (f := fun u : ℂ => 1 + u) (x := 0) hs
  let μ : ℂ := -((9 : ℂ) * 36⁻¹) ^ (1 * 3⁻¹ : ℂ)
  have he (u : ℂ) : evalWithPowers I P (Function.update env "x" (1 + u)) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.result =
      μ * cubeRootQuadraticSamplePrimitive E (-1) u := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    norm_num [env, quadraticCubeRootComplexCounterexample053, μ, cubeRootQuadraticSamplePrimitive, P, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one]
    have rt : I.root 3 2 = ComplexFunctions.sqrt 3 := rfl
    have atn (z : ℂ) : I.arctan z = (complexAwayFromLogCut E).arctan z := rfl
    have ln (z : ℂ) : I.ln z = Complex.log z := rfl
    have twice (w : ℂ) : w ^ (2 / 3 : ℂ) = (w ^ (1 / 3 : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    simp only [rt, atn, ln, twice]
    ring_nf
  have hμ : μ ≠ 0 := by
    dsimp only [μ]
    exact neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))
  apply cubeRootQuadraticSamplePrimitive_not_continuous E
  refine (hshift.const_mul μ⁻¹).congr (.of_forall fun u => ?_)
  dsimp only
  rw [he, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

end OSR.Rubi
