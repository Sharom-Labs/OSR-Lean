module

public import OSR.Rubi.C4.S4_1_2_2.StatedOffCutSubstitution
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

/-! # Rubi section 4.1.2.2: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule50_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule50_offCut.conditions rule50_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule50_offCut.conditions F' rule50_offCut.result
      rule50_offCut.integrals rule50_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule50_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j0) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (↑j1) := by linear_combination hj1
  have hba : a = b ∨ b = -a :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by grind)).imp Eq.symm id
  obtain rfl | rfl := hba
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have h3 : P.powDefined (a + a * I.sin (e + f * x)) ((↑j1)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k1 : P.pow (a + a * I.sin (e + f * x)) ((↑j1)) = (a + a * I.sin (e + f * x)) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have z1 : P.powDefined (1 + I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr1 : I.rootDefined (1 + I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
    have zn1 := L.pow.ne_zero _ _ z1
    have zs1 := L.root_sq _ zr1
    have ze1 := L.root_ne zr1 zn1
    have zp1 := L.pow_half _ zn1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr2 : I.rootDefined (1 + -1 * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
    have zn2 := L.pow.ne_zero _ _ z2
    have zs2 := L.root_sq _ zr2
    have ze2 := L.root_ne zr2 zn2
    have zp2 := L.pow_half _ zn2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 + j1 - 1) ((↑j1) + ((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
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
    have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x2 : 1 + I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x3 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
    have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_1])
    have b1 : a + a * I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N1 : a + a * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x2) (zpow_ne_zero _ x4)
    have y1_2 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have y1_4 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K1 : (a + a * I.sin (e + f * x)) ^ (j1 : ℤ) = (((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ)) * (((a) ^ j1) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b1) (by
        simp only [mul_zpow, one_zpow, y1_2, y1_4])
    have b2 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N2 : a ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x4
    have y2_4 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have b3 : 1 + I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N3 : 1 + I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x2
    have y3_2 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 + j1 - 1) : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K3 : (1 + I.sin (e + f * x)) ^ ((j0 + j1 - 1) : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + j1 - 1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_2])
    have b4 : 1 + -1 * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x3
    have y4_3 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have K4 : (1 + -1 * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_3])
    have pr0 : (I.cos (e + f * x)) ^ 2 = (1 + I.sin (e + f * x)) * (1 + -1 * I.sin (e + f * x)) := by
      first | (clear * - q0 rel0 p1 p2; grind) | grind
    have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 = (1 + I.sin (e + f * x)) ^ j0 * (1 + -1 * I.sin (e + f * x)) ^ j0 := by
      have h := congrArg (fun w => w ^ j0) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
      simpa only [mul_zpow, one_zpow, a1] using h
    have relp0j1 : ((I.cos (e + f * x)) ^ j1) ^ 2 = (1 + I.sin (e + f * x)) ^ j1 * (1 + -1 * I.sin (e + f * x)) ^ j1 := by
      have h := congrArg (fun w => w ^ j1) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j1 = ((I.cos (e + f * x)) ^ j1) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j1), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j1]
      simpa only [mul_zpow, one_zpow, a1] using h
    have i2 : P.powDefined (a) ((↑j1)) := by
      have := L.pow.int_defined (a) (j1) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
    have fi2 := L.alg.ne_zero _ _ i2
    have k2 : P.pow (a) ((↑j1)) = (a) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
    have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
    have gh2 := L.alg.ne_zero _ _ h2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try simp only [k0, k1, k2]
       try simp only [zp1, zp2]
       try simp only [K0, K1, K3, K4]
       have hX0 := zpow_ne_zero j0 x1
       generalize (I.cos (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x1
       generalize (I.cos (e + f * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero j0 x2
       generalize (1 + I.sin (e + f * x)) ^ j0 = X2 at *
       have hX3 := zpow_ne_zero j1 x2
       generalize (1 + I.sin (e + f * x)) ^ j1 = X3 at *
       have hX4 := zpow_ne_zero j0 x3
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X4 at *
       have hX5 := zpow_ne_zero j1 x3
       generalize (1 + -1 * I.sin (e + f * x)) ^ j1 = X5 at *
       have hX6 := zpow_ne_zero j0 x4
       generalize (a) ^ j0 = X6 at *
       have hX7 := zpow_ne_zero j1 x4
       generalize (a) ^ j1 = X7 at *
       generalize P.pow (d * I.sin (e + f * x)) (n) = Q0 at *
       generalize hB4 : 1 + -1 * I.sin (e + f * x) = B4 at *
       generalize hB2 : a + a * I.sin (e + f * x) = B2 at *
       generalize hB1 : d * I.sin (e + f * x) = B1 at *
       generalize hB3 : 1 + I.sin (e + f * x) = B3 at *
       generalize hB0 : I.cos (e + f * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 relp0j0 relp0j1 cc0 cs0 hB0 hB1 hB2 hB3 hB4; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 relp0j0 relp0j1 cc0 cs0 hB0 hB1 hB2 hB3 hB4 zs1 zs2 n1 n2 n3 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have h3 : P.powDefined (a + -a * I.sin (e + f * x)) ((↑j1)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k1 : P.pow (a + -a * I.sin (e + f * x)) ((↑j1)) = (a + -a * I.sin (e + f * x)) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have z1 : P.powDefined (1 + I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr1 : I.rootDefined (1 + I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
    have zn1 := L.pow.ne_zero _ _ z1
    have zs1 := L.root_sq _ zr1
    have ze1 := L.root_ne zr1 zn1
    have zp1 := L.pow_half _ zn1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr2 : I.rootDefined (1 + -1 * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
    have zn2 := L.pow.ne_zero _ _ z2
    have zs2 := L.root_sq _ zr2
    have ze2 := L.root_ne zr2 zn2
    have zp2 := L.pow_half _ zn2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 + j1 - 1) ((↑j1) + ((2 * ↑j0) + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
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
    have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x2 : 1 + I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x3 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
    have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_1])
    have b1 : a + -a * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N1 : a + -a * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x3) (zpow_ne_zero _ x4)
    have y1_3 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have y1_4 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K1 : (a + -a * I.sin (e + f * x)) ^ (j1 : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ)) * (((a) ^ j1) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b1) (by
        simp only [mul_zpow, one_zpow, y1_3, y1_4])
    have b2 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N2 : a ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x4
    have y2_4 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have b3 : 1 + I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N3 : 1 + I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x2
    have y3_2 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have K3 : (1 + I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_2])
    have b4 : 1 + -1 * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x2 x3 x4; grind) | grind)
    have N4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x3
    have y4_3 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 + j1 - 1) : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have K4 : (1 + -1 * I.sin (e + f * x)) ^ ((j0 + j1 - 1) : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + j1 - 1) : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_3])
    have pr0 : (I.cos (e + f * x)) ^ 2 = (1 + I.sin (e + f * x)) * (1 + -1 * I.sin (e + f * x)) := by
      first | (clear * - q0 rel0 p1 p2; grind) | grind
    have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 = (1 + I.sin (e + f * x)) ^ j0 * (1 + -1 * I.sin (e + f * x)) ^ j0 := by
      have h := congrArg (fun w => w ^ j0) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
      simpa only [mul_zpow, one_zpow, a1] using h
    have relp0j1 : ((I.cos (e + f * x)) ^ j1) ^ 2 = (1 + I.sin (e + f * x)) ^ j1 * (1 + -1 * I.sin (e + f * x)) ^ j1 := by
      have h := congrArg (fun w => w ^ j1) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j1 = ((I.cos (e + f * x)) ^ j1) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j1), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j1]
      simpa only [mul_zpow, one_zpow, a1] using h
    have i2 : P.powDefined (a) ((↑j1)) := by
      have := L.pow.int_defined (a) (j1) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
    have fi2 := L.alg.ne_zero _ _ i2
    have k2 : P.pow (a) ((↑j1)) = (a) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
    have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
    have gh2 := L.alg.ne_zero _ _ h2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try simp only [k0, k1, k2]
       try simp only [zp1, zp2]
       try simp only [K0, K1, K3, K4]
       have hX0 := zpow_ne_zero j0 x1
       generalize (I.cos (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x1
       generalize (I.cos (e + f * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero j0 x2
       generalize (1 + I.sin (e + f * x)) ^ j0 = X2 at *
       have hX3 := zpow_ne_zero j1 x2
       generalize (1 + I.sin (e + f * x)) ^ j1 = X3 at *
       have hX4 := zpow_ne_zero j0 x3
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X4 at *
       have hX5 := zpow_ne_zero j1 x3
       generalize (1 + -1 * I.sin (e + f * x)) ^ j1 = X5 at *
       have hX6 := zpow_ne_zero j0 x4
       generalize (a) ^ j0 = X6 at *
       have hX7 := zpow_ne_zero j1 x4
       generalize (a) ^ j1 = X7 at *
       generalize P.pow (d * I.sin (e + f * x)) (n) = Q0 at *
       generalize hB2 : a + -a * I.sin (e + f * x) = B2 at *
       generalize hB4 : 1 + -1 * I.sin (e + f * x) = B4 at *
       generalize hB1 : d * I.sin (e + f * x) = B1 at *
       generalize hB3 : 1 + I.sin (e + f * x) = B3 at *
       generalize hB0 : I.cos (e + f * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 relp0j0 relp0j1 cc0 cs0 hB0 hB1 hB2 hB3 hB4; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 relp0j0 relp0j1 cc0 cs0 hB0 hB1 hB2 hB3 hB4 zs1 zs2 n1 n2 n3 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rule50_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule50_offCut.conditions rule50_offCut.body rule50_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule50_offCut] at hc' hF
  simp only [rule50_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule50_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add (1)).congr fun v => by
        slope_values [rule50_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule50_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule50_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule50_offCut_v2fractional_complex : CRule.HoldsFX rule50_offCut.heads rule50_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule50_offCut.heads]) rule50_offCut_cut
    fun E => rule50_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule50_offCut]))

theorem rule51_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule51_offCut.conditions rule51_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule51_offCut.conditions F' rule51_offCut.result
      rule51_offCut.integrals rule51_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule51_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (a + -1 * b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 (j0 - 1) (m + (2 * ↑j0) * 2⁻¹ + -1 * 2⁻¹) h3 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 - 1) ((2 * ↑j0) * 2⁻¹ + -1 * 2⁻¹) z2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬a = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x5 : b ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : a = (a) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
  have y1_4 : ((a) ^ (1 : ℤ)) ^ ((2 * j0 - 2) : ℤ) = ((a) ^ j0) ^ (2 : ℤ) * (a) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K1 : (a) ^ ((2 * j0 - 2) : ℤ) = (((a) ^ j0) ^ (2 : ℤ) * (a) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 - 2) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_4])
  have b2 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N2 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x2
  have y2_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K2 : (a + b * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_2])
  have b3 : a + -1 * b * I.sin (e + f * x) = (a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x3
  have y3_3 : ((a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + -1 * b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K3 : (a + -1 * b * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + -1 * b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_3])
  have pr0 : (I.cos (e + f * x)) ^ 2 * (b) ^ 2 = (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) := by
    first | (clear * - q0 rel0 p1 p2 p3; grind) | grind
  have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 * ((b) ^ j0) ^ 2 = (a + b * I.sin (e + f * x)) ^ j0 * (a + -1 * b * I.sin (e + f * x)) ^ j0 := by
    have h := congrArg (fun w => w ^ j0) pr0
    have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
    have a5 : ((b) ^ 2) ^ j0 = ((b) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((b) ^ j0), ← zpow_natCast (b), ← zpow_mul, ← zpow_mul, mul_comm j0]
    simpa only [mul_zpow, one_zpow, a1, a5] using h
  have relj0a : (a ^ j0) ^ 2 = (b ^ j0) ^ 2 := by
    have h0 : a ^ 2 = b ^ 2 := by grind
    rw [← zpow_natCast (a ^ j0), ← zpow_natCast (b ^ j0), ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h0]
  have i1 : P.powDefined (a) ((2 * ↑j0) + -1 * 2) := by
    have := L.pow.int_defined (a) ((2 * j0 - 2)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 - 2) : ℤ)) : 𝕜) = (2 * ↑j0) + -1 * 2 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (a) ((2 * ↑j0) + -1 * 2) = (a) ^ ((2 * j0 - 2) : ℤ) := by
    rw [show ((2 * ↑j0) + -1 * 2 : 𝕜) = (((2 * j0 - 2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0, k1]
     try simp only [zp1, zp2]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x2
     generalize (a + b * I.sin (e + f * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (a + -1 * b * I.sin (e + f * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero j0 x4
     generalize (a) ^ j0 = X3 at *
     have hX4 := zpow_ne_zero j0 x5
     generalize (b) ^ j0 = X4 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB2 : a + b * I.sin (e + f * x) = B2 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 relp0j0 relj0a cc0 cs0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 p3 relp0j0 relj0a cc0 cs0 hB0 hB1 hB2 hB3 zs1 zs2 n1 n2 n3 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule51_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule51_offCut.conditions rule51_offCut.body rule51_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule51_offCut] at hc' hF
  simp only [rule51_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule51_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule51_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule51_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule51_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule51_offCut_v2fractional_complex : CRule.HoldsFX rule51_offCut.heads rule51_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule51_offCut.heads]) rule51_offCut_cut
    fun E => rule51_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule51_offCut]))

theorem rule53_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule53_offCut.conditions rule53_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule53_offCut.conditions F' rule53_offCut.result
      rule53_offCut.integrals rule53_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule53_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (↑j0) := by linear_combination hj0
  have hba : a = b ∨ b = -a :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by grind)).imp Eq.symm id
  obtain rfl | rfl := hba
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have h3 : P.powDefined (a + a * I.sin (e + f * x)) ((↑j0)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k0 : P.pow (a + a * I.sin (e + f * x)) ((↑j0)) = (a + a * I.sin (e + f * x)) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have z1 : P.powDefined (1 + I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
    have zn1 := L.pow.ne_zero _ _ z1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
    have zn2 := L.pow.ne_zero _ _ z2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 j0 ((↑j0) + (p + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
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
    have y2_2 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x2]
      first | done | (congr 1; ring)
    have i1 : P.powDefined (a) ((↑j0)) := by
      have := L.pow.int_defined (a) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
    have fi1 := L.alg.ne_zero _ _ i1
    have k1 : P.pow (a) ((↑j0)) = (a) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
    have cc1 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
    have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
    have cs1 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
    have gh1 := L.alg.ne_zero _ _ h1
    have gh2 := L.alg.ne_zero _ _ h2
    have gz1 := L.alg.ne_zero _ _ z1
    have gz2 := L.alg.ne_zero _ _ z2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try simp only [k0, k1]
       try simp only [K0]
       have hX0 := zpow_ne_zero j0 x2
       generalize (1 + I.sin (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j0 x4
       generalize (a) ^ j0 = X1 at *
       generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
       generalize P.pow (d * I.sin (e + f * x)) (n) = Q1 at *
       generalize P.pow (1 + I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q2 at *
       generalize P.pow (1 + -1 * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q3 at *
       generalize hB4 : 1 + -1 * I.sin (e + f * x) = B4 at *
       generalize hB2 : a + a * I.sin (e + f * x) = B2 at *
       generalize hB0 : g * I.cos (e + f * x) = B0 at *
       generalize hB1 : d * I.sin (e + f * x) = B1 at *
       generalize hB3 : 1 + I.sin (e + f * x) = B3 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       field_simp
       first
         | done
         | ring1
         | (clear * - q0 rel0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 hB4; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 hB4 n1 n2 n3 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have h3 : P.powDefined (a + -a * I.sin (e + f * x)) ((↑j0)) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have k0 : P.pow (a + -a * I.sin (e + f * x)) ((↑j0)) = (a + -a * I.sin (e + f * x)) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have z1 : P.powDefined (1 + I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
    have zn1 := L.pow.ne_zero _ _ z1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
    have zn2 := L.pow.ne_zero _ _ z2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 j0 ((↑j0) + (p + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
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
    have y2_3 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have i1 : P.powDefined (a) ((↑j0)) := by
      have := L.pow.int_defined (a) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
    have fi1 := L.alg.ne_zero _ _ i1
    have k1 : P.pow (a) ((↑j0)) = (a) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
    have cc1 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
    have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
    have cs1 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
    have gh1 := L.alg.ne_zero _ _ h1
    have gh2 := L.alg.ne_zero _ _ h2
    have gz1 := L.alg.ne_zero _ _ z1
    have gz2 := L.alg.ne_zero _ _ z2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try simp only [k0, k1]
       try simp only [K0]
       have hX0 := zpow_ne_zero j0 x3
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j0 x4
       generalize (a) ^ j0 = X1 at *
       generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
       generalize P.pow (d * I.sin (e + f * x)) (n) = Q1 at *
       generalize P.pow (1 + I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q2 at *
       generalize P.pow (1 + -1 * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q3 at *
       generalize hB2 : a + -a * I.sin (e + f * x) = B2 at *
       generalize hB4 : 1 + -1 * I.sin (e + f * x) = B4 at *
       generalize hB0 : g * I.cos (e + f * x) = B0 at *
       generalize hB1 : d * I.sin (e + f * x) = B1 at *
       generalize hB3 : 1 + I.sin (e + f * x) = B3 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
       field_simp
       first
         | done
         | ring1
         | (clear * - q0 rel0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 hB4; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 hB4 n1 n2 n3 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rule53_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule53_offCut.conditions rule53_offCut.body rule53_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule53_offCut] at hc' hF
  simp only [rule53_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule53_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add (1)).congr fun v => by
        slope_values [rule53_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule53_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule53_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule53_offCut_v2fractional_complex : CRule.HoldsFX rule53_offCut.heads rule53_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule53_offCut.heads]) rule53_offCut_cut
    fun E => rule53_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule53_offCut]))

theorem rule54_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule54_offCut.conditions rule54_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule54_offCut.conditions F' rule54_offCut.result
      rule54_offCut.integrals rule54_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule54_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 1 0 (m + (p + -1) * 2⁻¹) h3 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cc1 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cs1 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q2 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q3 at *
     generalize P.pow (a + -1 * b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q4 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB2 : a + b * I.sin (e + f * x) = B2 at *
     generalize hB0 : g * I.cos (e + f * x) = B0 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 rel0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 n1 n2 n3 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule54_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule54_offCut.conditions rule54_offCut.body rule54_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule54_offCut] at hc' hF
  simp only [rule54_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule54_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule54_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule54_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule54_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule54_offCut_v2fractional_complex : CRule.HoldsFX rule54_offCut.heads rule54_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54_offCut.heads]) rule54_offCut_cut
    fun E => rule54_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule54_offCut]))

theorem rule87_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule87_offCut.conditions rule87_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule87_offCut.conditions F' rule87_offCut.result
      rule87_offCut.integrals rule87_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule87_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j0) := by linear_combination 2 * hj0
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (↑j1) := by linear_combination hj1
  have hba : a = b ∨ b = -a :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by grind)).imp Eq.symm id
  obtain rfl | rfl := hba
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (a + a * I.sin (e + f * x)) ((↑j1)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k1 : P.pow (a + a * I.sin (e + f * x)) ((↑j1)) = (a + a * I.sin (e + f * x)) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have z1 : P.powDefined (1 + I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr1 : I.rootDefined (1 + I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
    have zn1 := L.pow.ne_zero _ _ z1
    have zs1 := L.root_sq _ zr1
    have ze1 := L.root_ne zr1 zn1
    have zp1 := L.pow_half _ zn1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr2 : I.rootDefined (1 + -1 * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
    have zn2 := L.pow.ne_zero _ _ z2
    have zs2 := L.root_sq _ zr2
    have ze2 := L.root_ne zr2 zn2
    have zp2 := L.pow_half _ zn2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 + j1 - 1) ((↑j1) + ((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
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
    have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x3 : 1 + I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x5 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
    have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_1])
    have b1 : a + a * I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N1 : a + a * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x3) (zpow_ne_zero _ x5)
    have y1_3 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have y1_5 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have K1 : (a + a * I.sin (e + f * x)) ^ (j1 : ℤ) = (((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ)) * (((a) ^ j1) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b1) (by
        simp only [mul_zpow, one_zpow, y1_3, y1_5])
    have b2 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N2 : a ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x5
    have y2_5 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have b3 : 1 + I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N3 : 1 + I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x3
    have y3_3 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 + j1 - 1) : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have K3 : (1 + I.sin (e + f * x)) ^ ((j0 + j1 - 1) : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + j1 - 1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_3])
    have b4 : 1 + -1 * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x4
    have y4_4 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K4 : (1 + -1 * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_4])
    have pr0 : (I.cos (e + f * x)) ^ 2 = (1 + I.sin (e + f * x)) * (1 + -1 * I.sin (e + f * x)) := by
      first | (clear * - q0 rel0 p1 p2; grind) | grind
    have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 = (1 + I.sin (e + f * x)) ^ j0 * (1 + -1 * I.sin (e + f * x)) ^ j0 := by
      have h := congrArg (fun w => w ^ j0) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
      simpa only [mul_zpow, one_zpow, a1] using h
    have relp0j1 : ((I.cos (e + f * x)) ^ j1) ^ 2 = (1 + I.sin (e + f * x)) ^ j1 * (1 + -1 * I.sin (e + f * x)) ^ j1 := by
      have h := congrArg (fun w => w ^ j1) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j1 = ((I.cos (e + f * x)) ^ j1) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j1), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j1]
      simpa only [mul_zpow, one_zpow, a1] using h
    have i2 : P.powDefined (a) ((↑j1)) := by
      have := L.pow.int_defined (a) (j1) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
    have fi2 := L.alg.ne_zero _ _ i2
    have k2 : P.pow (a) ((↑j1)) = (a) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have gh3 := L.alg.ne_zero _ _ h3
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try simp only [k0, k1, k2]
       try simp only [zp1, zp2]
       try simp only [K0, K1, K3, K4]
       have hX0 := zpow_ne_zero j0 x1
       generalize (I.cos (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x1
       generalize (I.cos (e + f * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero j0 x3
       generalize (1 + I.sin (e + f * x)) ^ j0 = X2 at *
       have hX3 := zpow_ne_zero j1 x3
       generalize (1 + I.sin (e + f * x)) ^ j1 = X3 at *
       have hX4 := zpow_ne_zero j0 x4
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X4 at *
       have hX5 := zpow_ne_zero j1 x4
       generalize (1 + -1 * I.sin (e + f * x)) ^ j1 = X5 at *
       have hX6 := zpow_ne_zero j0 x5
       generalize (a) ^ j0 = X6 at *
       have hX7 := zpow_ne_zero j1 x5
       generalize (a) ^ j1 = X7 at *
       generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q0 at *
       generalize hB4 : 1 + -1 * I.sin (e + f * x) = B4 at *
       generalize hB1 : a + a * I.sin (e + f * x) = B1 at *
       generalize hB2 : c + d * I.sin (e + f * x) = B2 at *
       generalize hB3 : 1 + I.sin (e + f * x) = B3 at *
       generalize hB0 : I.cos (e + f * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 relp0j0 relp0j1 hB0 hB1 hB2 hB3 hB4; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 relp0j0 relp0j1 hB0 hB1 hB2 hB3 hB4 zs1 zs2 n1 n2 n3 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
      rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (a + -a * I.sin (e + f * x)) ((↑j1)) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
    have k1 : P.pow (a + -a * I.sin (e + f * x)) ((↑j1)) = (a + -a * I.sin (e + f * x)) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
    have n3 := L.pow.ne_zero _ _ h3
    have z1 : P.powDefined (1 + I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr1 : I.rootDefined (1 + I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
    have zn1 := L.pow.ne_zero _ _ z1
    have zs1 := L.root_sq _ zr1
    have ze1 := L.root_ne zr1 zn1
    have zp1 := L.pow_half _ zn1
    have z2 : P.powDefined (1 + -1 * I.sin (e + f * x)) 2⁻¹ := by assumption
    have zr2 : I.rootDefined (1 + -1 * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
    have zn2 := L.pow.ne_zero _ _ z2
    have zs2 := L.root_sq _ zr2
    have ze2 := L.root_ne zr2 zn2
    have zp2 := L.pow_half _ zn2
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 + j1 - 1) ((↑j1) + ((2 * ↑j0) + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
    have f1 := L.alg.ne_zero _ _ d1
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
    have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x3 : 1 + I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x5 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
    have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x1]
      first | done | (congr 1; ring)
    have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_1])
    have b1 : a + -a * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N1 : a + -a * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x4) (zpow_ne_zero _ x5)
    have y1_4 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have y1_5 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have K1 : (a + -a * I.sin (e + f * x)) ^ (j1 : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ)) * (((a) ^ j1) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j1 : ℤ)) b1) (by
        simp only [mul_zpow, one_zpow, y1_4, y1_5])
    have b2 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N2 : a ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x5
    have y2_5 : ((a) ^ (1 : ℤ)) ^ (j1 : ℤ) = ((a) ^ j1) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have b3 : 1 + I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N3 : 1 + I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x3
    have y3_3 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have K3 : (1 + I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b3) (by
        simp only [mul_zpow, one_zpow, y3_3])
    have b4 : 1 + -1 * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x1 x3 x4 x5; grind) | grind)
    have N4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by rw [b4]; exact zpow_ne_zero _ x4
    have y4_4 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 + j1 - 1) : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K4 : (1 + -1 * I.sin (e + f * x)) ^ ((j0 + j1 - 1) : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * ((1 + -1 * I.sin (e + f * x)) ^ j1) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 + j1 - 1) : ℤ)) b4) (by
        simp only [mul_zpow, one_zpow, y4_4])
    have pr0 : (I.cos (e + f * x)) ^ 2 = (1 + I.sin (e + f * x)) * (1 + -1 * I.sin (e + f * x)) := by
      first | (clear * - q0 rel0 p1 p2; grind) | grind
    have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 = (1 + I.sin (e + f * x)) ^ j0 * (1 + -1 * I.sin (e + f * x)) ^ j0 := by
      have h := congrArg (fun w => w ^ j0) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
      simpa only [mul_zpow, one_zpow, a1] using h
    have relp0j1 : ((I.cos (e + f * x)) ^ j1) ^ 2 = (1 + I.sin (e + f * x)) ^ j1 * (1 + -1 * I.sin (e + f * x)) ^ j1 := by
      have h := congrArg (fun w => w ^ j1) pr0
      have a1 : ((I.cos (e + f * x)) ^ 2) ^ j1 = ((I.cos (e + f * x)) ^ j1) ^ 2 := by
        rw [← zpow_natCast ((I.cos (e + f * x)) ^ j1), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j1]
      simpa only [mul_zpow, one_zpow, a1] using h
    have i2 : P.powDefined (a) ((↑j1)) := by
      have := L.pow.int_defined (a) (j1) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j1 : ℤ)) : 𝕜) = (↑j1) by push_cast; ring] at this
    have fi2 := L.alg.ne_zero _ _ i2
    have k2 : P.pow (a) ((↑j1)) = (a) ^ (j1 : ℤ) := by
      rw [show ((↑j1) : 𝕜) = ((j1 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have gh3 := L.alg.ne_zero _ _ h3
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try rw [e1]
       try simp only [k0, k1, k2]
       try simp only [zp1, zp2]
       try simp only [K0, K1, K3, K4]
       have hX0 := zpow_ne_zero j0 x1
       generalize (I.cos (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j1 x1
       generalize (I.cos (e + f * x)) ^ j1 = X1 at *
       have hX2 := zpow_ne_zero j0 x3
       generalize (1 + I.sin (e + f * x)) ^ j0 = X2 at *
       have hX3 := zpow_ne_zero j1 x3
       generalize (1 + I.sin (e + f * x)) ^ j1 = X3 at *
       have hX4 := zpow_ne_zero j0 x4
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X4 at *
       have hX5 := zpow_ne_zero j1 x4
       generalize (1 + -1 * I.sin (e + f * x)) ^ j1 = X5 at *
       have hX6 := zpow_ne_zero j0 x5
       generalize (a) ^ j0 = X6 at *
       have hX7 := zpow_ne_zero j1 x5
       generalize (a) ^ j1 = X7 at *
       generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q0 at *
       generalize hB1 : a + -a * I.sin (e + f * x) = B1 at *
       generalize hB4 : 1 + -1 * I.sin (e + f * x) = B4 at *
       generalize hB2 : c + d * I.sin (e + f * x) = B2 at *
       generalize hB3 : 1 + I.sin (e + f * x) = B3 at *
       generalize hB0 : I.cos (e + f * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 relp0j0 relp0j1 hB0 hB1 hB2 hB3 hB4; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 relp0j0 relp0j1 hB0 hB1 hB2 hB3 hB4 zs1 zs2 n1 n2 n3 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))

theorem rule87_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule87_offCut.conditions rule87_offCut.body rule87_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule87_offCut] at hc' hF
  simp only [rule87_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule87_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add (1)).congr fun v => by
        slope_values [rule87_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule87_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule87_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule87_offCut_v2fractional_complex : CRule.HoldsFX rule87_offCut.heads rule87_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule87_offCut.heads]) rule87_offCut_cut
    fun E => rule87_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule87_offCut]))

theorem rule88_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule88_offCut.conditions rule88_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule88_offCut.conditions F' rule88_offCut.result
      rule88_offCut.integrals rule88_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule88_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (a + -1 * b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 (j0 - 1) (m + (2 * ↑j0) * 2⁻¹ + -1 * 2⁻¹) h2 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (j0 - 1) ((2 * ↑j0) * 2⁻¹ + -1 * 2⁻¹) z2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬a = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x5 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x6 : b ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x4 x5 x6; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : a = (a) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x4 x5 x6; grind) | grind)
  have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
  have y1_5 : ((a) ^ (1 : ℤ)) ^ ((2 * j0 - 2) : ℤ) = ((a) ^ j0) ^ (2 : ℤ) * (a) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x5]
    first | done | (congr 1; ring)
  have K1 : (a) ^ ((2 * j0 - 2) : ℤ) = (((a) ^ j0) ^ (2 : ℤ) * (a) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 - 2) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_5])
  have b2 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x4 x5 x6; grind) | grind)
  have N2 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x2
  have y2_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K2 : (a + b * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_2])
  have b3 : a + -1 * b * I.sin (e + f * x) = (a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x4 x5 x6; grind) | grind)
  have N3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x4
  have y3_4 : ((a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + -1 * b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K3 : (a + -1 * b * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + -1 * b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_4])
  have pr0 : (I.cos (e + f * x)) ^ 2 * (b) ^ 2 = (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) := by
    first | (clear * - q0 rel0 p1 p2 p3; grind) | grind
  have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 * ((b) ^ j0) ^ 2 = (a + b * I.sin (e + f * x)) ^ j0 * (a + -1 * b * I.sin (e + f * x)) ^ j0 := by
    have h := congrArg (fun w => w ^ j0) pr0
    have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
    have a6 : ((b) ^ 2) ^ j0 = ((b) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((b) ^ j0), ← zpow_natCast (b), ← zpow_mul, ← zpow_mul, mul_comm j0]
    simpa only [mul_zpow, one_zpow, a1, a6] using h
  have relj0a : (a ^ j0) ^ 2 = (b ^ j0) ^ 2 := by
    have h0 : a ^ 2 = b ^ 2 := by grind
    rw [← zpow_natCast (a ^ j0), ← zpow_natCast (b ^ j0), ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h0]
  have i1 : P.powDefined (a) ((2 * ↑j0) + -1 * 2) := by
    have := L.pow.int_defined (a) ((2 * j0 - 2)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 - 2) : ℤ)) : 𝕜) = (2 * ↑j0) + -1 * 2 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (a) ((2 * ↑j0) + -1 * 2) = (a) ^ ((2 * j0 - 2) : ℤ) := by
    rw [show ((2 * ↑j0) + -1 * 2 : 𝕜) = (((2 * j0 - 2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0, k1]
     try simp only [zp1, zp2]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x2
     generalize (a + b * I.sin (e + f * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x4
     generalize (a + -1 * b * I.sin (e + f * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero j0 x5
     generalize (a) ^ j0 = X3 at *
     have hX4 := zpow_ne_zero j0 x6
     generalize (b) ^ j0 = X4 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q1 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB2 : c + d * I.sin (e + f * x) = B2 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 relp0j0 relj0a hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 p3 relp0j0 relj0a hB0 hB1 hB2 hB3 zs1 zs2 n1 n2 n3 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule88_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule88_offCut.conditions rule88_offCut.body rule88_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule88_offCut] at hc' hF
  simp only [rule88_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule88_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule88_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule88_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule88_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule88_offCut_v2fractional_complex : CRule.HoldsFX rule88_offCut.heads rule88_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule88_offCut.heads]) rule88_offCut_cut
    fun E => rule88_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule88_offCut]))

theorem rule91_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule91_offCut.conditions rule91_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule91_offCut.conditions F' rule91_offCut.result
      rule91_offCut.integrals rule91_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule91_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 1 0 (m + (p + -1) * 2⁻¹) h2 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gh3 := L.alg.ne_zero _ _ h3
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q2 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q3 at *
     generalize P.pow (a + -1 * b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q4 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB2 : c + d * I.sin (e + f * x) = B2 at *
     generalize hB0 : g * I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 rel0 cc0 cs0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 cc0 cs0 hB0 hB1 hB2 hB3 n1 n2 n3 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule91_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule91_offCut.conditions rule91_offCut.body rule91_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule91_offCut] at hc' hF
  simp only [rule91_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule91_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule91_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule91_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule91_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule91_offCut_v2fractional_complex : CRule.HoldsFX rule91_offCut.heads rule91_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule91_offCut.heads]) rule91_offCut_cut
    fun E => rule91_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule91_offCut]))

end OSR.Rubi.S4_1_2_2
