module

public import OSR.Rubi.C4.S4_1_2_1.StatedOffCutSubstitution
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

/-! # Rubi section 4.1.2.1: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule51_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule51_offCut.conditions rule51_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule51_offCut.conditions F' rule51_offCut.result
      rule51_offCut.integrals rule51_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule51_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (↑j0) := by linear_combination hj0
  have hba : a = b ∨ b = -a :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by grind)).imp Eq.symm id
  obtain rfl | rfl := hba
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (a + a * I.sin (e + f * x)) ((↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (a + a * I.sin (e + f * x)) ((↑j0)) = (a + a * I.sin (e + f * x)) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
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
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 - 1) ((↑j0) + -1 * 2⁻¹) z1 z1 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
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
    have p1 : ¬a = 0 := by first | assumption | grind
    have p2 : ¬f = 0 := by first | assumption | grind
    have x3 : 1 + I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x5 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : a + a * I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x3 x5; grind) | grind)
    have N0 : a + a * I.sin (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x3) (zpow_ne_zero _ x5)
    have y0_3 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have y0_5 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have K0 : (a + a * I.sin (e + f * x)) ^ (j0 : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ)) * (((a) ^ j0) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_3, y0_5])
    have b1 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x3 x5; grind) | grind)
    have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
    have y1_5 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have b2 : 1 + I.sin (e + f * x) = (1 + I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x3 x5; grind) | grind)
    have N2 : 1 + I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x3
    have y2_3 : ((1 + I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x3]
      first | done | (congr 1; ring)
    have K2 : (1 + I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_3])
    have i1 : P.powDefined (a) ((↑j0)) := by
      have := L.pow.int_defined (a) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
    have fi1 := L.alg.ne_zero _ _ i1
    have k1 : P.pow (a) ((↑j0)) = (a) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have gh2 := L.alg.ne_zero _ _ h2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try simp only [k0, k1]
       try simp only [zp1, zp2]
       try simp only [K0, K2]
       have hX0 := zpow_ne_zero j0 x3
       generalize (1 + I.sin (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j0 x5
       generalize (a) ^ j0 = X1 at *
       generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q0 at *
       generalize hB3 : 1 + -1 * I.sin (e + f * x) = B3 at *
       generalize hB0 : a + a * I.sin (e + f * x) = B0 at *
       generalize hB1 : c + d * I.sin (e + f * x) = B1 at *
       generalize hB2 : 1 + I.sin (e + f * x) = B2 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 hB0 hB1 hB2 hB3; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 hB0 hB1 hB2 hB3 zs1 zs2 n1 n2 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (a + -a * I.sin (e + f * x)) ((↑j0)) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
    have k0 : P.pow (a + -a * I.sin (e + f * x)) ((↑j0)) = (a + -a * I.sin (e + f * x)) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have h2 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
    have n2 := L.pow.ne_zero _ _ h2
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
    obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 - 1) ((↑j0) + -1 * 2⁻¹) z2 z2 (by push_cast; ring)
    have f0 := L.alg.ne_zero _ _ d0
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
    have p1 : ¬a = 0 := by first | assumption | grind
    have p2 : ¬f = 0 := by first | assumption | grind
    have x4 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have x5 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
    have b0 : a + -a * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) * (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x4 x5; grind) | grind)
    have N0 : a + -a * I.sin (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x4) (zpow_ne_zero _ x5)
    have y0_4 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have y0_5 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have K0 : (a + -a * I.sin (e + f * x)) ^ (j0 : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ)) * (((a) ^ j0) ^ (1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b0) (by
        simp only [mul_zpow, one_zpow, y0_4, y0_5])
    have b1 : a = (a) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x4 x5; grind) | grind)
    have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x5
    have y1_5 : ((a) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a) ^ j0) ^ (1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x5]
      first | done | (congr 1; ring)
    have b2 : 1 + -1 * I.sin (e + f * x) = (1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ) := by
      first
        | (simp only [zpow_one]; done)
        | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
           try field_simp
           first | done | (clear * - q0 rel0 p1 p2 x4 x5; grind) | grind)
    have N2 : 1 + -1 * I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x4
    have y2_4 : ((1 + -1 * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ) := by
      simp only [← zpow_mul, ← zpow_add₀ x4]
      first | done | (congr 1; ring)
    have K2 : (1 + -1 * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((1 + -1 * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (1 + -1 * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
      Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
        simp only [mul_zpow, one_zpow, y2_4])
    have i1 : P.powDefined (a) ((↑j0)) := by
      have := L.pow.int_defined (a) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
      rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0) by push_cast; ring] at this
    have fi1 := L.alg.ne_zero _ _ i1
    have k1 : P.pow (a) ((↑j0)) = (a) ^ (j0 : ℤ) := by
      rw [show ((↑j0) : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
    have gh2 := L.alg.ne_zero _ _ h2
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try rw [e0]
       try simp only [k0, k1]
       try simp only [zp1, zp2]
       try simp only [K0, K2]
       have hX0 := zpow_ne_zero j0 x4
       generalize (1 + -1 * I.sin (e + f * x)) ^ j0 = X0 at *
       have hX1 := zpow_ne_zero j0 x5
       generalize (a) ^ j0 = X1 at *
       generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q0 at *
       generalize hB0 : a + -a * I.sin (e + f * x) = B0 at *
       generalize hB3 : 1 + -1 * I.sin (e + f * x) = B3 at *
       generalize hB1 : c + d * I.sin (e + f * x) = B1 at *
       generalize hB2 : 1 + I.sin (e + f * x) = B2 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 hB0 hB1 hB2 hB3; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 hB0 hB1 hB2 hB3 zs1 zs2 n1 n2 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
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
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add (1)).congr fun v => by
        slope_values [rule51_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule51_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule51_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule51_offCut_v2fractional_complex : CRule.HoldsFX rule51_offCut.heads rule51_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule51_offCut.heads]) rule51_offCut_cut
    fun E => rule51_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule51_offCut]))

theorem rule55_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule55_offCut.conditions rule55_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule55_offCut.conditions F' rule55_offCut.result
      rule55_offCut.integrals rule55_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule55_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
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
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬b = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q1 at *
     generalize hB2 : a + -1 * b * I.sin (e + f * x) = B2 at *
     generalize hB0 : a + b * I.sin (e + f * x) = B0 at *
     generalize hB1 : c + d * I.sin (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 hB0 hB1 hB2 zs1 zs2 n1 n2 zn2; grind))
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

theorem rule55_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule55_offCut.conditions rule55_offCut.body rule55_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule55_offCut] at hc' hF
  simp only [rule55_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule55_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule55_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule55_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule55_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule55_offCut_v2fractional_complex : CRule.HoldsFX rule55_offCut.heads rule55_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule55_offCut.heads]) rule55_offCut_cut
    fun E => rule55_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule55_offCut]))

theorem rule22_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule22_offCut.conditions rule22_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule22_offCut.conditions F' rule22_offCut.result
      rule22_offCut.integrals rule22_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule22_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have hba : c = d ∨ d = -c :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by grind)).imp Eq.symm id
  obtain rfl | rfl := hba
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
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
    have hb0 : 1 + c * c⁻¹ * I.sin (e + f * x) = 1 + I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have hb1 : 1 + -1 * c * c⁻¹ * I.sin (e + f * x) = 1 + -1 * I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have rel0 : c ^ 2 + -1 * c ^ 2 = 0 := by first | assumption | grind
    have p1 : ¬f = 0 := by first | assumption | grind
    have p2 : ¬c = 0 := by first | assumption | grind
    have gh1 := L.alg.ne_zero _ _ h1
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [zp1, zp2]
       generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
       generalize hB2 : 1 + -1 * I.sin (e + f * x) = B2 at *
       generalize hB0 : a + b * I.sin (e + f * x) = B0 at *
       generalize hB1 : 1 + I.sin (e + f * x) = B1 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 hB0 hB1 hB2; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 hB0 hB1 hB2 zs1 zs2 n1 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
    all_goals try first
      | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
      | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
      | exact .inr (.inl (by grind))
  · have q0 := L.fn.sq (e + f * x)
    have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
    have n1 := L.pow.ne_zero _ _ h1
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
    have hb0 : 1 + -c * c⁻¹ * I.sin (e + f * x) = 1 + -1 * I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have hb1 : 1 + -1 * -c * c⁻¹ * I.sin (e + f * x) = 1 + I.sin (e + f * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have rel0 : c ^ 2 + -1 * (-c) ^ 2 = 0 := by first | assumption | grind
    have p1 : ¬f = 0 := by first | assumption | grind
    have p2 : ¬c = 0 := by first | assumption | grind
    have gh1 := L.alg.ne_zero _ _ h1
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0, hb1]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [zp1, zp2]
       generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
       generalize hB2 : 1 + -1 * I.sin (e + f * x) = B2 at *
       generalize hB0 : a + b * I.sin (e + f * x) = B0 at *
       generalize hB1 : 1 + I.sin (e + f * x) = B1 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
       field_simp
       try simp only [zs1, zs2]
       first
         | done
         | ring1
         | (clear * - q0 rel0 hB0 hB1 hB2; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 hB0 hB1 hB2 zs1 zs2 n1 zn1 zn2; grind))
    all_goals try first
      | assumption
      | trivial
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
      | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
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

theorem rule43_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule43_offCut.conditions rule43_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule43_offCut.conditions F' rule43_offCut.result
      rule43_offCut.integrals rule43_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule43_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have hr1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := by assumption
  have n1 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by assumption : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + -1 * b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬b = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [rp1, zp1]
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q0 at *
     generalize hB2 : a + -1 * b * I.sin (e + f * x) = B2 at *
     generalize hB0 : a + b * I.sin (e + f * x) = B0 at *
     generalize hB1 : c + d * I.sin (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, rs1, zs1]
     field_simp
     try simp only [rs1, zs1]
     first
       | done
       | ring1
       | (clear * - q0 rel0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 hB0 hB1 hB2 rs1 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule43_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule43_offCut.conditions rule43_offCut.body rule43_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule43_offCut] at hc' hF
  simp only [rule43_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule43_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule43_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule43_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule43_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule43_offCut_v2fractional_complex : CRule.HoldsFX rule43_offCut.heads rule43_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule43_offCut.heads]) rule43_offCut_cut
    fun E => rule43_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule43_offCut]))

end OSR.Rubi.S4_1_2_1
