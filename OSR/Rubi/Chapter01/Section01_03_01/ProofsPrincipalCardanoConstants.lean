module

public import OSR.Rubi.Chapter01.Section01_03_01.ProofsUnsplitCardano
import OSR.Toolkit.CardanoFactors
import OSR.Toolkit.RootQuadraticReadings

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! # Cardano factors with principal stationary coefficients -/

/-- Only the cubic's leading coefficient and the written Cardano denominator must be nonzero.
The constant discriminant and constant cube-root base need not avoid a branch cut. -/
def rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants : CalculusRule :=
  { rubi01_03_01Rule015UnsplitCardanoFactors with
    id := "integration.rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants"
    legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:15"
    conditions := [.ne (.var "d") (.int 0), .defined (cardanoPrincipalRoot cardanoSquareRoot)] }

noncomputable def rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants.heads : List HeadSemantics := []

private theorem cardano_resolvent_principal (a b d s : ℂ)
    (hs : s ^ 2 = 4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) :
    let z := -9 * a * d ^ 2 + ComplexFunctions.sqrt 3 * d * s
    let u := z ^ (3 : ℂ)⁻¹
    (u ^ 3) ^ 2 + 18 * a * d ^ 2 * u ^ 3 = 12 * b ^ 3 * d ^ 3 := by
  dsimp only
  rw [Complex.cpow_ofNat_inv_pow _ 3]
  have h3 : ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 := Complex.cpow_ofNat_inv_pow _ 2
  linear_combination (d ^ 2 * s ^ 2) * h3 + 3 * d ^ 2 * hs


/-- Principal Cardano constants give the cubic product, even when the stationary
square root or cube root lies on its cut. -/
theorem principal_cardano_product (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ)
    (hz : (-9 * env "a" * env "d" ^ 2 + ComplexFunctions.sqrt 3 * env "d" *
      ComplexFunctions.sqrt (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2)) ≠ 0) :
    let value := evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
    value (cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot)) *
      value (cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot)) = env "d" ^ 2 * value cardanoCubic := by
  obtain ⟨pr, _, _, sq, _⟩ := root_quadratic_readings_complex E
  let u := (-9 * env "a" * env "d" ^ 2 + ComplexFunctions.sqrt 3 * env "d" *
      ComplexFunctions.sqrt (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2)) ^ (3 : ℂ)⁻¹
  have hu : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hz)
  have hres := cardano_resolvent_principal (env "a") (env "b") (env "d") _
    (Complex.cpow_ofNat_inv_pow (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2) 2)
  change (u ^ 3) ^ 2 + 18 * env "a" * env "d" ^ 2 * u ^ 3 = _ at hres
  obtain ⟨_, h2, h3, h12, h18⟩ := cube_roots_of_numerals (InterpretationLaws.complexWithHeads E)
    (fun n hn => by refine ⟨?_, ?_, ?_⟩ <;> simp [hn])
  simp only [pr, one_mul] at h2 h3 h12 h18
  have prod := cardano_factorization h2 h3 h12 h18 hu hres
  dsimp only
  simp only [cardanoLinear, cardanoQuadratic, cardanoPrincipalRoot, cardanoCube, cardanoSquareRoot,
    cardanoDiscriminant, cardanoCubic, cubeRootOfNumeral, evalWithPowers, pr, sq, Complex.cpow_neg_one, Complex.cpow_ofNat,
    Function.update_apply, String.reduceEq, ite_false, ite_true, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    one_mul]
  exact prod v

set_option maxRecDepth 1024 in
/-- The constant cube root occurs in denominators, but its base need not avoid its cut. -/
theorem principal_cardano_factors_defined (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ)
    (hz : (-9 * env "a" * env "d" ^ 2 + ComplexFunctions.sqrt 3 * env "d" *
      ComplexFunctions.sqrt (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2)) ≠ 0) :
    let D := HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex ["x"] (Function.update env "x" v)
    D (cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot)) ∧
      D (cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot)) := by
  obtain ⟨pr, _, ti, sq, _⟩ := root_quadratic_readings_complex E
  let u := (-9 * env "a" * env "d" ^ 2 + ComplexFunctions.sqrt 3 * env "d" *
      ComplexFunctions.sqrt (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2)) ^ (3 : ℂ)⁻¹
  have hu : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hz)
  have h2n : (2 : ℂ) ^ (3 : ℂ)⁻¹ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have h3n : (3 : ℂ) ^ (3 : ℂ)⁻¹ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have h12n : (12 : ℂ) ^ (3 : ℂ)⁻¹ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have h18n : (18 : ℂ) ^ (3 : ℂ)⁻¹ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  simp (config := {decide := true}) only [cardanoLinear, cardanoQuadratic, cardanoPrincipalRoot, cardanoCube,
    cardanoSquareRoot, cardanoDiscriminant, cubeRootOfNumeral, HasValueOffCuts, Expr.variesWith, Expr.varList,
    List.any_cons, List.any_nil, Expr.closed, PrincipalDomain.complex, evalWithPowers, pr, sq, ti,
    Complex.cpow_neg_one, Complex.cpow_ofNat, Int.cast_ofNat, Int.cast_neg, Int.cast_one, intValue?_eq_some_iff,
    exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff, Function.update_apply,
    String.reduceEq, ite_false, ite_true, one_mul, true_and, and_true, false_and, false_or, true_or]
  have hu' := hu
  dsimp [u] at hu'
  simp only [neg_mul] at hz hu'
  simp [hz, hu', h2n, h3n, h12n, h18n]

set_option maxRecDepth 1024 in
theorem rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants_holds_complex :
    rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants.HoldsForAllExponentsWithHeads
      rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants.heads .complex := by
  refine ⟨by simp [rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine ⟨fun h => False.elim (h rfl), (fun _ _ _ _ _ he => by cases he), ?_⟩
  intro env hc t hF
  simp only [rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants,
    rubi01_03_01Rule015UnsplitCardanoFactors, rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨pr, pn, ti, sq, sr, _⟩ := root_quadratic_readings_complex E
  simp (config := {decide := true}) only [cardanoPrincipalRoot, cardanoCube, cardanoSquareRoot, cardanoDiscriminant,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
    Expr.varList, List.any_nil, List.any_cons, Bool.or_false, List.contains_nil, Bool.false_or,
    PrincipalDomain.complex, Expr.closed, evalWithPowers, pr, pn, sq, ti, Complex.cpow_neg_one,
    Complex.cpow_ofNat, intValue?_eq_some_iff, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    true_and, and_true, false_and, false_or, not_false_eq_true] at hc
  simp only [rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants,
    rubi01_03_01Rule015UnsplitCardanoFactors, rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, List.map_cons, List.map_nil,
    undefinedAtZerosOf, undefinedOnBranchCutsOf, List.mem_cons, List.mem_nil_iff, or_false, forall_eq,
    assignmentWithIntegralValues] at hF ⊢
  change (∀ᶠ v in 𝓝 t, HasValueOffCuts _ _ .complex ["x", "I1"] (Function.update env "x" v) (cardanoBody true)) at hF
  simp only [Int.cast_zero, Int.cast_ofNat, neg_mul, exists_int_eq_two_iff, exists_int_eq_three_iff, exists_int_eq_neg_one_iff, true_or, true_and] at hc
  have hd : env "d" ≠ 0 := hc.1
  have hz : (-9 * env "a" * env "d" ^ 2 + ComplexFunctions.sqrt 3 * env "d" *
      ComplexFunctions.sqrt (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2)) ≠ 0 := by
    norm_num at hc
    rcases hc.2 with ⟨n, hn, _⟩ | h
    · exact (inv_three_ne_int n (by simpa using hn)).elim
    · simpa only [neg_mul] using h
  have base (v : ℂ) : evalWithPowers _ (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (.app2 .mul (.pow (.pow (.var "d") (.int 2)) (.int (-1)))
        (.app2 .mul (cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot))
          (cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot)))) = env "a" + env "b" * v + env "d" * v ^ 3 := by
    simp only [evalWithPowers, pr, Complex.cpow_neg_one, Complex.cpow_ofNat, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, Function.update_apply, String.reduceEq, ite_false]
    rw [principal_cardano_product E env v hz, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hd), one_mul]
    simp only [cardanoCubic, evalWithPowers, pr, Complex.cpow_ofNat, Int.cast_ofNat, Function.update_apply,
      String.reduceEq, ite_false, ite_true]
  refine ⟨hF.mono fun v hv => ?_, ?_⟩
  · simp (config := {decide := true}) only [unsplitCardano, HasValueOffCuts, Expr.variesWith, Expr.varList,
      List.any_cons, List.any_nil, Expr.closed, base, true_and, and_true, false_or, false_and]
    refine ⟨?_, ?_, ?_⟩
    · exact hv.1
    · refine ⟨?_, principal_cardano_factors_defined E env v hz⟩
      simp (config := {decide := true}) [evalWithPowers, pr, ti, Complex.cpow_ofNat,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, PrincipalDomain.complex, hd]
    · have hv' := hv.2.2.2.resolve_left (by simp [Expr.closed])
      change (PowerExtension.complexWithHeads E).powDefined
        (evalWithPowers _ (PowerExtension.complexWithHeads E) (Function.update env "x" v) cardanoCubic) (env "p") at hv'
      change (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * v + env "d" * v ^ 3) (env "p")
      simpa only [cardanoCubic, evalWithPowers, pr, Complex.cpow_ofNat, Int.cast_ofNat,
        Function.update_apply, String.reduceEq, ite_true, ite_false] using hv'
  · intro Φ hΦ
    refine ⟨.of_forall fun _ => trivial, ?_⟩
    convert hΦ using 1
    · funext v
      change Φ "I1" v = Φ "I1" v
      rfl
    · change _ = _ * (PowerExtension.complexWithHeads E).pow
        (evalWithPowers _ (PowerExtension.complexWithHeads E) (Function.update env "x" t)
          (.app2 .mul (.pow (.pow (.var "d") (.int 2)) (.int (-1)))
            (.app2 .mul (cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot))
              (cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot))))) (env "p")
      rw [base]
      simp only [evalWithPowers, pr, Complex.cpow_ofNat, Function.update_apply, String.reduceEq,
        ite_false, ite_true, Int.cast_ofNat, cardanoWeight]

/-- The Cardano base is nonzero even when the discriminant is `-81`. -/
theorem principal_cardano_sample_base_nonzero :
    (-9 : ℂ) + ComplexFunctions.sqrt 3 * ComplexFunctions.sqrt (-81) ≠ 0 := by
  have h3 : ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 := Complex.cpow_ofNat_inv_pow _ 2
  have h81 : ComplexFunctions.sqrt (-81 : ℂ) ^ 2 = -81 := Complex.cpow_ofNat_inv_pow _ 2
  intro h
  have hh := congrArg (· ^ (2 : ℕ)) (show ComplexFunctions.sqrt (3 : ℂ) * ComplexFunctions.sqrt (-81) = 9 by
    linear_combination h)
  rw [mul_pow, h3, h81] at hh
  norm_num at hh

/-- The written discriminant is `-81` at `a=d=1`, `b=-3`. The cubic and the affine weight
are positive at `x=2`, while the principal cube-root base has nonzero imaginary part. -/
theorem rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants_instance_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun n => if n = "b" then -3 else if n = "p" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      ∀ᶠ v in 𝓝 (2 : ℂ), HasValueOffCuts I P .complex r.varyingVariables (Function.update env r.x v) r.body := by
  obtain ⟨pr, pn, ti, sq, sr, _⟩ := root_quadratic_readings_complex E
  have hz := principal_cardano_sample_base_nonzero
  refine ⟨?_, ?_⟩
  · simp only [rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants,
      rubi01_03_01Rule015UnsplitCardanoFactors, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp (config := {decide := true}) only [cardanoPrincipalRoot, cardanoCube, cardanoSquareRoot, cardanoDiscriminant,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, List.any_nil, List.any_cons, Bool.or_false, List.contains_nil, Bool.false_or,
      PrincipalDomain.complex, Expr.closed, evalWithPowers, pr, pn, sq, ti, Complex.cpow_neg_one,
      Complex.cpow_ofNat, intValue?_eq_some_iff, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      true_and, and_true, false_and, false_or, not_false_eq_true, String.reduceEq, ite_true, ite_false,
      exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff, true_or]
    norm_num [hz]
  · have hW : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have hC : ContinuousAt (fun v : ℂ => 1 + -3 * v + v ^ 3) 2 := by fun_prop
    filter_upwards [hW.eventually_ne (show (1 + 2 : ℂ) ≠ 0 by norm_num),
      hC.eventually_ne (show (1 + -3 * 2 + 2 ^ 3 : ℂ) ≠ 0 by norm_num)] with v hw hc
    change HasValueOffCuts _ _ .complex ["x", "I1"] _ (cardanoBody true)
    refine ⟨⟨⟨trivial, trivial, trivial⟩, trivial, .inr ?_⟩,
      ⟨⟨⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, trivial, .inl ⟨rfl, 3, ?_⟩⟩⟩, trivial, .inr ?_⟩⟩
    · change (PowerExtension.complexWithHeads E).powDefined (1 + 1 * v) 1
      simpa using (InterpretationLaws.complexWithHeads E).pow.int_defined _ 1 hw
    · exact ⟨(FieldInterpretation.complex.toInt?_eq _ _).2 (by simp [evalWithPowers]), fun h => by omega⟩
    · change (PowerExtension.complexWithHeads E).powDefined
        (1 + -3 * v + 1 * (PowerExtension.complexWithHeads E).pow v 3) (-1)
      simpa only [pr, Complex.cpow_ofNat, one_mul, pn] using hc

end OSR.Rubi
