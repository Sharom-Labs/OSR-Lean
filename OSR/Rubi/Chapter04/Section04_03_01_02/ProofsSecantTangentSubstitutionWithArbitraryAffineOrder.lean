module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
/-- The written expansion or substitution without routing tests. -/
def rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder : CalculusRule := { rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:30"
  conditions := [.int (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])),
    .int (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.conditions rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.body F'
      [((.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.conditions F' rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.result
      rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.integrals rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder] at hc hF hz ⊢
  slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts] at hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [m * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (d * I.fn .sec (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.tan (e + f * x)) n := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.fn .sec (e + f * x) ^ 2) (m * 2⁻¹ + -1) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-2 * j) (2 * (m * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (1 - j) (m * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : 1 + (b * I.tan (e + f * x)) ^ 2 * (b ^ 2)⁻¹ = I.fn .sec (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬d = 0 := left_ne_zero_of_mul n1
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : d ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : a * I.cos (e + f * x) + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : a + b * I.tan (e + f * x) = (I.cos (e + f * x)) ^ (-1 : ℤ) * (a * I.cos (e + f * x) + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 p1 p2 x1 x2 x3; grind) | grind)
  have N0 : a + b * I.tan (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have b1 : d = (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 p1 p2 x1 x2 x3; grind) | grind)
  have N1 : d ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((d) ^ (1 : ℤ)) ^ ((2 * j) : ℤ) = ((d) ^ j) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K1 : (d) ^ ((2 * j) : ℤ) = (((d) ^ j) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_2])
  have b2 : d * I.fn .sec (e + f * x) = (I.cos (e + f * x)) ^ (-1 : ℤ) * (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 p1 p2 x1 x2 x3; grind) | grind)
  have N2 : d * I.fn .sec (e + f * x) ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x2)
  have y2_1 : ((I.cos (e + f * x)) ^ (-1 : ℤ)) ^ ((-2 * j) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y2_2 : ((d) ^ (1 : ℤ)) ^ ((-2 * j) : ℤ) = ((d) ^ j) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K2 : (d * I.fn .sec (e + f * x)) ^ ((-2 * j) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (2 : ℤ)) * (((d) ^ j) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1, y2_2])
  have b3 : I.fn .sec (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 p0 p1 p2 x1 x2 x3; grind) | grind)
  have N3 : I.fn .sec (e + f * x) ^ 2 ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (e + f * x)) ^ (-2 : ℤ)) ^ ((1 - j) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (I.fn .sec (e + f * x) ^ 2) ^ ((1 - j) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((1 - j) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have i1 : P.powDefined (d) (2 * ↑j) := by
    have := L.pow.int_defined (d) ((2 * j)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j) : ℤ)) : 𝕜) = 2 * ↑j by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (d) (2 * ↑j) = (d) ^ ((2 * j) : ℤ) := by
    rw [show (2 * ↑j : 𝕜) = (((2 * j) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have gh1 := L.alg.ne_zero _ _ h1
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k1]
     try simp only [K1, K2, K3]
     have hX0 := zpow_ne_zero j x1
     generalize (I.cos (e + f * x)) ^ j = X0 at *
     have hX2 := zpow_ne_zero j x2
     generalize (d) ^ j = X2 at *
     have hX4 := zpow_ne_zero j x3
     generalize (a * I.cos (e + f * x) + b * I.sin (e + f * x)) ^ j = X4 at *
     generalize P.pow (a + b * I.tan (e + f * x)) n = R at *
     generalize P.pow (d * I.fn .sec (e + f * x)) (m) = Q0 at *
     generalize P.pow (I.fn .sec (e + f * x) ^ 2) (m * 2⁻¹ + -1) = Q1 at *
     generalize hB0 : d * I.fn .sec (e + f * x) = B0 at *
     generalize hB1 : a + b * I.tan (e + f * x) = B1 at *
     generalize hB2 : I.fn .sec (e + f * x) ^ 2 = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     first
       | done
       | ring1
       | (clear * - q0 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 p0 p1 p2 cc0 hB0 hB1 hB2 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.conditions rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.body rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder] at hc' hF
  simp only [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder, rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder] at ⊢
      slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts] at hv ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_secant_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts] at hv
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).congr fun v => by
      slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.heads rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder.heads]) rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder_branch_cuts_thin_complex
    fun E => rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder, rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts]))

theorem rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder_instance_complex :
    let r := rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCutsWithArbitraryAffineOrder, rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, K.pow_neg_one,
    ComplexFunctions.sec, Complex.one_mem_slitPlane, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, intValue?]

end OSR.Rubi
