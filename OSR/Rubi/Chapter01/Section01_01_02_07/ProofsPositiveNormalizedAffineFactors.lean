module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedLocallyConstantFactor
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.PowerIdentities

@[expose] public section
noncomputable section

/-! # Removing cuts of affine factors at integral order -/

/-! On the real positive-factor chart, the source quadratic and both normalized
factors are positive. The constant term of the quadratic need not be positive. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Both real factors are positive on this chart, including when the constant term is negative. -/
def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors : CalculusRule :=
  { rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors"
    legacyId := rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.legacyId
    offCutReal := rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .gt (.var "b") (.int 0), .gt (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors.heads : List HeadSemantics := rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors.heads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors.heads, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  refine ⟨?_, ?_⟩
  · unfold BranchCutsLeaveAPoint
    intro env hc _
    let L := InterpretationLaws.realWithHeads E
    let K := L.pow
    simp [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc
    obtain ⟨hQ, hb, hc, hd⟩ := hc
    change 0 < env "b" at hb
    change 0 < env "c" at hc
    have hQ' : env "b" * env "c" ^ 2 + env "a" * env "d" ^ 2 = 0 := by
      simpa only [K.pow_two] using hQ
    let t := 2 * env "c" / env "d"
    have c0 := hc.ne'
    have u : 0 < 1 + env "d" * t * (env "c")⁻¹ := by
      have hu : 1 + env "d" * t * (env "c")⁻¹ = 3 := by dsimp [t]; field_simp; ring
      rw [hu]; norm_num
    have v : 0 < env "a" * (env "c")⁻¹ + env "b" * t * (env "d")⁻¹ := by
      have hv : env "a" * (env "c")⁻¹ + env "b" * t * (env "d")⁻¹ = env "b" * env "c" / (env "d")^2 := by
        dsimp [t]
        linear_combination (norm := (field_simp; ring1)) ((env "c")⁻¹ * ((env "d")⁻¹)^2) * hQ'
      rw [hv]; positivity
    have cu : Continuous (fun y : ℝ => 1 + env "d" * y * (env "c")⁻¹) := by fun_prop
    have cv : Continuous (fun y : ℝ => env "a" * (env "c")⁻¹ + env "b" * y * (env "d")⁻¹) := by fun_prop
    have h1 : ∀ᶠ y in 𝓝 t, 0 < 1 + env "d" * y * (env "c")⁻¹ :=
      IsOpen.eventually_mem (isOpen_lt continuous_const cu) u
    have h2 : ∀ᶠ y in 𝓝 t, 0 < env "a" * (env "c")⁻¹ + env "b" * y * (env "d")⁻¹ :=
      IsOpen.eventually_mem (isOpen_lt continuous_const cv) v
    refine ⟨t, h1.mp (h2.mono fun y hv hu => ?_)⟩
    rw [definedWithPowers_undefinedOnBranchCutsOf_real]
    simp [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, c0, hd]
    have e : env "a" + env "b" * y^2 = env "c" * (1 + env "d" * y * (env "c")⁻¹) *
        (env "a" * (env "c")⁻¹ + env "b" * y * (env "d")⁻¹) := by
      linear_combination (norm := (field_simp; ring1)) (-y * (env "c" * env "d")⁻¹) * hQ'
    have hcy : 0 < env "c" + env "d" * y := by
      convert mul_pos hc hu using 1; field_simp
    exact ⟨⟨.inl hcy, .inl (e.symm ▸ mul_pos (mul_pos hc hu) hv)⟩, hu, hv⟩
  · let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    have L : InterpretationLaws I P := InterpretationLaws.realWithHeads E
    refine L.rewriting_holds_of_equal_logarithmic_derivatives (F := rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.body)
      (zs := [(rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]!, .var "n"), (rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]!, .var "p"),
        (rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]!, .var "p")])
      ?_ _ (by rfl) (by decide) ?_
    · intro env _ x hx
      have defined := fun y => (definedWithPowers_undefinedOnBranchCutsOf_real rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex (E := E) (env := Function.update env "x" y))
      have h y hy := (defined y).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hy)
      refine ⟨hx.mono fun y hy => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (h y hy).1, ?_, ?_⟩
      · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, CalculusRule.awayFromBranchCuts, evalWithPowers_undefinedOnBranchCutsOf]; rfl
      · intro z hz
        have hmem : z.1 ∈ rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> simp [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting]
        have hp := ((h x hx.self_of_nhds).2 z.1 hmem).2
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hp
        exact .inl hp
    · intro env hc x hN hz
      simp only [CalculusRule.awayFromBranchCuts] at hc ⊢
      have hF := hN.self_of_nhds
      simp only [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, List.getElem!_cons_zero, List.getElem!_cons_succ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors] at hc hF hz ⊢
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
      obtain ⟨q1, hb, hc, hd⟩ := hc
      change 0 < c at hc
      have c0 := hc.ne'
      have sc0 : c + d * x = c * (1 + d * x * c⁻¹) := by field_simp
      obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) (.inr hc) sc0 (by grind) (by grind)
      obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
          (by assumption)
        (by assumption) (by ring)
      rw [sg0]
      simp only [se0, zpow_zero, zpow_one, mul_one]
      have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
        ring
      simp only [oh0]
      have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
      have v00n := L.pow.ne_zero _ _ dv00
      have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
          ⟨dv00, rfl⟩
      have nv00 := v00.ne_zero L
      have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
      have v01 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
          ⟨dv01, rfl⟩
      have nv01 := v01.ne_zero L
      obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
          (by ring)
      obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (n + p)) (by ring)
      have d3 := v01.1
      have dv10 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
      have v10n := L.pow.ne_zero _ _ dv10
      have v10 : PowerEquals P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
          (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv10, rfl⟩
      have nv10 := v10.ne_zero L
      obtain ⟨d4, w4⟩ := ((PowerEquals.int L v10n (1)).add L v10).congr (b := (p + 1))
          (by ring)
      have d5 := v10.1
      have g_c : c ≠ 0 := by grind
      have g_d : d ≠ 0 := by grind
      have e0 : (a + (b * (x) ^ 2)) = (c) * ((1 + ((d * x) * (c)⁻¹))) *
          (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) := by
        linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((c * d))⁻¹) * q1
      have u00 : PowerEquals P ((a + (b * (x) ^ 2))) (p) (P.pow ((a + (b * (x) ^ 2))) (p)) :=
          ⟨by grind, rfl⟩
      have u0n := L.pow.ne_zero _ _ u00.1
      have nu00 := u00.ne_zero L
      have d6 := u00.1
      obtain ⟨d7, w7⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
          (by ring)
      have l0 : ((b * (2 * x ^ 1 * 1))) * ((a + (b * (x) ^ 2)))⁻¹ = (((d * 1) * (c)⁻¹)) *
          ((1 + ((d * x) * (c)⁻¹)))⁻¹ + (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ :=
          logDeriv_of_eq_const_mul_product (k := c) u0n v00n v10n (e0.trans (by ring1)) (by
        linear_combination (norm := (field_simp; ring1)) ((-1) * ((c * d))⁻¹) * q1)
      refine ⟨by grind, by grind, ?_, ?_⟩
      · linear_combination ((p + 1)) * l0
      · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * (x) ^ 2)) := ⟨_, rfl⟩
        have f0 := hu0.trans e0
        simp only [← hu0] at nu00 u0n w7 ⊢
        generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
        generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v1b at *
        simp only [w1, w2, w4, w7, zpow_neg_one]
        generalize P.pow v0b (p) = yv0 at *
        generalize P.pow v0b (n) = yv1 at *
        generalize P.pow v1b (p) = yv2 at *
        generalize P.pow u0b (p) = yv3 at *
        simp only [f0]
        field_simp

/-- The chart contains a point with a negative constant term and nonintegral quadratic order. -/
theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors_instance_real :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "p" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 2) rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors.body := by
  norm_num [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveFactors, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, Int.cast_ofNat, Real.rpow_natCast]

end OSR.Rubi
