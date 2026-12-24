module

public import OSR.Rubi.C4.S4_1_1_2.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap
public import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.1.1.2: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule22_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule22_offCut.conditions rule22_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule22_offCut.conditions F' rule22_offCut.result
      rule22_offCut.integrals rule22_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule22_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (↑j0) := by linear_combination hj0
  have hba : a = b ∨ b = -a :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by grind)).imp Eq.symm id
  obtain rfl | rfl := hba
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have h2 : P.powDefined (a + a * I.sin (e + f * x)) ((↑j0)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k0 : P.pow (a + a * I.sin (e + f * x)) ((↑j0)) = (a + a * I.sin (e + f * x)) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have z1 : P.powDefined (1 + I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
    have zn1 := L.pow.ne_zero _ _ z1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
    have zn2 := L.pow.ne_zero _ _ z2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 1 (p + 1) h1 h1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 - 1) ((↑j0) + (p + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
    obtain ⟨d2, e2⟩ := L.alg.combo L.pow 1 0 (-1) ((p + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f2 := L.alg.ne_zero _ _ d2
    have hb0 : 1 + a * a⁻¹ * I.sin (e + f * x) = 1 + I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have hb1 : 1 + -1 * a * a⁻¹ * I.sin (e + f * x) = 1 + -1 * I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have rel0 : a ^ 2 + -1 * a ^ 2 = 0 := by first | assumption | grind
    have p1 : ¬f = 0 := by first | assumption | grind
    have p2 : ¬a = 0 := by first | assumption | grind
    have x2 : 1 + I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : a + a * I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x2 x4; grind) | grind)
    have N0 : a + a * I.sin (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x2) (zpow_ne_zero _ x4)
    have y0_2 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have y0_4 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K0 : (a + a * I.sin (e + f * x)) ^ (j0 : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ)) * (((a) ^ j0) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_2, y0_4])
    have b1 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x2 x4; grind) | grind)
    have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
    have y1_4 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have b2 : 1 + I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x2 x4; grind) | grind)
    have N2 : 1 + I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x2
    have y2_2 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K2 : (1 + I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_2])
    have i1 : P.powDefined (a) ((↑j0)) := by
      have := L.pow.int_defined (a) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
    have fi1 := L.alg.ne_zero _ _ i1
    have k1 : P.pow (a) ((↑j0)) = (a) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
    have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
    have gh1 := L.alg.ne_zero _ _ h1
    have gz1 := L.alg.ne_zero _ _ z1
    have gz2 := L.alg.ne_zero _ _ z2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try rw [e2]
       try simp only [k0, k1]
       try simp only [K0, K2]
       have hX0 := zpow_ne_zero j0 x2
       generalize (1 + I.sin (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j0 x4
       generalize (a) ^ j0 = X1 at *
       generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
       generalize P.pow (1 + I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q1 at *
       generalize P.pow (1 + -1 * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q2 at *
       generalize hB3 : 1 + -1 * I.sin (e + f * x) = B3 at *
       generalize hB1 : a + a * I.sin (e + f * x) = B1 at *
       generalize hB0 : g * I.cos (e + f * x) = B0 at *
       generalize hB2 : 1 + I.sin (e + f * x) = B2 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       field_simp
       first
         | done
         | ring1
         | (clear * - q0 rel0 cc0 cs0 hB0 hB1 hB2 hB3; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 cc0 cs0 hB0 hB1 hB2 hB3 n1 n2 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1, e2]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have h2 : P.powDefined (a + -a * I.sin (e + f * x)) ((↑j0)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k0 : P.pow (a + -a * I.sin (e + f * x)) ((↑j0)) = (a + -a * I.sin (e + f * x)) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have z1 : P.powDefined (1 + I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
    have zn1 := L.pow.ne_zero _ _ z1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
    have zn2 := L.pow.ne_zero _ _ z2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 1 (p + 1) h1 h1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-1) ((p + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
    obtain ⟨d2, e2⟩ := L.alg.combo L.pow 1 0 (j0 - 1) ((↑j0) + (p + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f2 := L.alg.ne_zero _ _ d2
    have hb0 : 1 + -a * a⁻¹ * I.sin (e + f * x) = 1 + -1 * I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have hb1 : 1 + -1 * -a * a⁻¹ * I.sin (e + f * x) = 1 + I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have rel0 : a ^ 2 + -1 * (-a) ^ 2 = 0 := by first | assumption | grind
    have p1 : ¬f = 0 := by first | assumption | grind
    have p2 : ¬a = 0 := by first | assumption | grind
    have x3 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : a + -a * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x3 x4; grind) | grind)
    have N0 : a + -a * I.sin (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x3) (zpow_ne_zero _ x4)
    have y0_3 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have y0_4 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K0 : (a + -a * I.sin (e + f * x)) ^ (j0 : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ)) * (((a) ^ j0) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_3, y0_4])
    have b1 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x3 x4; grind) | grind)
    have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
    have y1_4 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have b2 : 1 + -1 * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x3 x4; grind) | grind)
    have N2 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x3
    have y2_3 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have K2 : (1 + -1 * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_3])
    have i1 : P.powDefined (a) ((↑j0)) := by
      have := L.pow.int_defined (a) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
    have fi1 := L.alg.ne_zero _ _ i1
    have k1 : P.pow (a) ((↑j0)) = (a) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
    have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
    have gh1 := L.alg.ne_zero _ _ h1
    have gz1 := L.alg.ne_zero _ _ z1
    have gz2 := L.alg.ne_zero _ _ z2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try rw [e2]
       try simp only [k0, k1]
       try simp only [K0, K2]
       have hX0 := zpow_ne_zero j0 x3
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j0 x4
       generalize (a) ^ j0 = X1 at *
       generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
       generalize P.pow (1 + I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q1 at *
       generalize P.pow (1 + -1 * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q2 at *
       generalize hB1 : a + -a * I.sin (e + f * x) = B1 at *
       generalize hB3 : 1 + -1 * I.sin (e + f * x) = B3 at *
       generalize hB0 : g * I.cos (e + f * x) = B0 at *
       generalize hB2 : 1 + I.sin (e + f * x) = B2 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       field_simp
       first
         | done
         | ring1
         | (clear * - q0 rel0 cc0 cs0 hB0 hB1 hB2 hB3; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 cc0 cs0 hB0 hB1 hB2 hB3 n1 n2 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1, e2]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rule22_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule22_offCut.conditions rule22_offCut.body rule22_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule22_offCut] at hc' hF
  simp only [rule22_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule22_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add (1)).congr fun v => by
        slope_values [rule22_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule22_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule22_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule22_offCut_v2fractional_complex : CRule.HoldsFX rule22_offCut.heads rule22_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22_offCut.heads]) rule22_offCut_cut
    fun E => rule22_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule22_offCut]))

theorem rule23_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule23_offCut.conditions rule23_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule23_offCut.conditions F' rule23_offCut.result
      rule23_offCut.integrals rule23_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule23_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 1 (p + 1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 1 (-1) (m + (p + -1) * 2⁻¹) h2 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  obtain ⟨d2, e2⟩ := L.alg.combo L.pow 1 0 (-1) ((p + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
  have f2 := L.alg.ne_zero _ _ d2
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try rw [e2]
     generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q2 at *
     generalize P.pow (a + -1 * b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q3 at *
     generalize hB2 : a + -1 * b * I.sin (e + f * x) = B2 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB0 : g * I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 rel0 cc0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 cc0 cs0 hB0 hB1 hB2 n1 n2 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1, e2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule23_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23_offCut.conditions rule23_offCut.body rule23_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule23_offCut] at hc' hF
  simp only [rule23_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule23_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule23_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule23_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule23_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule23_offCut_v2fractional_complex : CRule.HoldsFX rule23_offCut.heads rule23_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23_offCut.heads]) rule23_offCut_cut
    fun E => rule23_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule23_offCut]))

theorem rule38_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule38_offCut.conditions rule38_offCut.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule38_offCut.conditions F' rule38_offCut.result
      rule38_offCut.integrals rule38_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule38_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have cd0 : a + -1 * b ≠ 0 := by first | assumption | (intro h0; grind)
  have cd1 : a + -b ≠ 0 := by intro h0; exact cd0 (by linear_combination h0)
  have cd2 : a + b ≠ 0 := by first | assumption | (intro h0; grind)
  have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (1 + -1 * (a + b * I.sin (e + f * x)) * (a + -1 * b)⁻¹) ((p + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (1 + -1 * (a + b * I.sin (e + f * x)) * (a + b)⁻¹) ((p + -1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : b * (a + b)⁻¹ + -1 * b * I.sin (e + f * x) * (a + b)⁻¹ = 1 + -1 * (a + b * I.sin (e + f * x)) * (a + b)⁻¹ := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : -1 * b * (a + -1 * b)⁻¹ + -1 * b * I.sin (e + f * x) * (a + -1 * b)⁻¹ = 1 + -1 * (a + b * I.sin (e + f * x)) * (a + -1 * b)⁻¹ := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬a = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize P.pow (1 + -1 * (a + b * I.sin (e + f * x)) * (a + -1 * b)⁻¹) ((p + -1) * 2⁻¹) = Q2 at *
     generalize P.pow (1 + -1 * (a + b * I.sin (e + f * x)) * (a + b)⁻¹) ((p + -1) * 2⁻¹) = Q3 at *
     generalize hB2 : 1 + -1 * (a + b * I.sin (e + f * x)) * (a + -1 * b)⁻¹ = B2 at *
     generalize hB3 : 1 + -1 * (a + b * I.sin (e + f * x)) * (a + b)⁻¹ = B3 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB0 : g * I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     try field_simp at hB2
     try field_simp at hB3
     first
       | done
       | ring1
       | (clear * - cd0 cd1 cd2 q0 cc0 cs0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - cd0 cd1 cd2 q0 p0 p1 p2 p3 cc0 cs0 hB0 hB1 hB2 hB3 n1 n2 zn1 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule38_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule38_offCut.conditions rule38_offCut.body rule38_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule38_offCut] at hc' hF
  simp only [rule38_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule38_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((((((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).const_mul (c := -1) (by grind)).const_mul (c := ((env "a") + -1 * (env "b"))⁻¹) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule38_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule38_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((((((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).const_mul (c := -1) (by grind)).const_mul (c := ((env "a") + (env "b"))⁻¹) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule38_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule38_offCut_v2fractional_complex : CRule.HoldsFX rule38_offCut.heads rule38_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule38_offCut.heads]) rule38_offCut_cut
    fun E => rule38_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule38_offCut]))

end OSR.Rubi.S4_1_1_2
