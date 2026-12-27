module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-! The two linear factors can be combined using the opposite product as a second
chart. The quotient of the original and new powers is locally constant wherever
all three bases avoid their respective cuts. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Wherever the original powers are defined, the product of their nonzero bases
avoids at least one of the two opposite cuts. -/
theorem linear_product_mem_slitPlane_or_neg {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    u * v ∈ Complex.slitPlane ∨ -(u * v) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_or_neg_mem_slitPlane (mul_ne_zero hu hv)

/-- The product is nonconstant if either its quadratic or linear coefficient is nonzero. -/
def oppositeProductVaries : Condition :=
  .or (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))
    (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0))

/-- `rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers : CalculusRule where
  id := "integration.rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))) (.var "m")))]
  independent := ["a", "b", "m", "c", "d"]
  offCutComplex := [(.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))))]
  priority := 200100
  description := "RUBI 1.1.1.2 #24: opposite product chart over ℂ"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:24" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#24"
  conditions := [.or oppositeProductVaries
    (.defined (.pow (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "c")))
      (.app2 .div (.int 1) (.int 2))))]

noncomputable def rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads : List HeadSemantics := []

theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.body F'
      [((.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c"))
        (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.var "a") (.var "d"))) (.var "x")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions F' rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.result rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers] at hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (-1 * (a * c + (b * c + a * d) * x + b * d * x ^ 2)) m := hz
  have ev : -1 * (a * c + (b * c + a * d) * x + b * d * x ^ 2) = -1 * (a + b * x) * (c + d * x) := by
    ring
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := -1 * (b * c + a * d + b * d * (2 * x ^ 1))) (v' := b) (w' := d) v0 u0
      w0 ev (by
      ring)
    simp only [neg_one_mul, inv_neg, neg_mul_neg] at s
    linear_combination -m * s
  · generalize P.pow (-1 * (a * c + (b * c + a * d) * x + b * d * x ^ 2)) m = y1 at *
    field_simp

theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.body rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.offCutComplex := by
  have hVary : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" [oppositeProductVaries]
      rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.body
      rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.offCutComplex := by
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    unfold oppositeProductVaries at hc
    slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers] at hc
    simp only [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers] at hv ⊢,
        (((hasNonzeroDerivativeNear_quadratic (b := (env "b") * (env "c") + (env "a") * (env "d"))
          (c := (env "b") * (env "d")) (.var t) (.of_forall fun v => differentiableAt_id)
          (by grind)).const_add ((env "a") * (env "c"))).const_mul (neg_ne_zero.mpr one_ne_zero)).congr fun v => by
        slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers]
        ring⟩
  intro env hc t hF
  have hc' := hc (rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions.head!)
    (by simp [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers])
  change ConditionHoldsWithPowers _ _ env oppositeProductVaries ∨ _ at hc'
  rcases hc' with hv | hconst
  · exact hVary env (by simpa using hv) t hF
  · by_cases h : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env oppositeProductVaries
    · exact hVary env (by simpa using h) t hF
    · unfold oppositeProductVaries at h
      simp only [ConditionHoldsWithPowers] at h hconst

      slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers] at h hconst
      refine ((eventually_eventually_nhds.2 (hF.mono fun y hy => ?_)).frequently)
      apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
      refine ⟨hy, fun e he => ?_⟩
      simp only [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers, List.mem_cons, List.not_mem_nil, or_false] at he
      subst e
      slope_values [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers]
      push Not at h
      constructor
      · exact .inl ⟨2, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 (by norm_num),
          by omega⟩
      · rw [h.1, h.2, zero_mul, zero_mul, add_zero, add_zero]
        rcases hconst with ⟨k, hk, _⟩ | hk
        · exact (one_half_ne_int k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact hk.elim id fun h => (h.2.elim one_half_ne_int).elim

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads]) rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers]))


/-- `rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers : CalculusRule where
  id := "integration.rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers"
  legacyId := rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.legacyId
  shape := .antiderivRec
  x := "x"
  body := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.body
  result := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.result
  integrals := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.integrals
  independent := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.independent
  offCutComplex := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.offCutComplex
  priority := 200101
  description := "RUBI 1.1.1.2 #25: opposite product chart over ℂ"
  provenance := rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.provenance
  conditions := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions

noncomputable def rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads : List HeadSemantics := []

theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads
    rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers .complex :=
  rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_complex

noncomputable def oppositeProductEnv : String → ℂ
  | "a" => 2 * Complex.I
  | "b" => -Complex.I
  | "c" => 3 * Complex.I
  | "d" => -Complex.I
  | "m" => 1 / 2
  | _ => 1

/-- At x = 1 the source factors are i and 2i, while their product is −2. -/
theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting (rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.offCutComplex.head!) oppositeProductEnv 1 ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
        (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update oppositeProductEnv "x" 1)
        (rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.offCutComplex.head!) ∈ Complex.slitPlane := by
  constructor
  · apply integral_cut_point_instance_of_defined (by analytic_power_expression)
    all_goals integral_cut_point_values [oppositeProductEnv, rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting]
  · integral_cut_point_values [oppositeProductEnv, rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers]

theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_crosses_old_cut :
    IntegralCutPointInstance rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting (rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.offCutComplex.head!) oppositeProductEnv 1 ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
        (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update oppositeProductEnv "x" 1)
        (rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.offCutComplex.head!) ∈ Complex.slitPlane :=
  rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_crosses_old_cut

/-- Two constant factors, or either one constant: `a = c = i`, each slope is
chosen independently from `0` and `i`, and the common exponent is `1/2`. -/
noncomputable def oppositeProductSlopeEnv (b d : Bool) : String → ℂ
  | "a" | "c" => Complex.I
  | "b" => if b then Complex.I else 0
  | "d" => if d then Complex.I else 0
  | "m" => 1 / 2
  | _ => 1

theorem opposite_product_accepts_constant_factors (b d : Bool) :
    ∀ c ∈ rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
        (PowerExtension.complexWithHeads reciprocalCutHeads) (oppositeProductSlopeEnv b d) c := by
  cases b <;> cases d <;>
    norm_num [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers, oppositeProductVaries, oppositeProductSlopeEnv,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Complex.mem_slitPlane_iff]

def rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers with
    id := "integration.rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct"
    conditions := [.or oppositeProductVaries (.offCutComplex (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "c"))))] }

noncomputable def rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct_holds_complex :
    rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions) (by decide) (by simp [rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads])
    rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_complex

/-- Rule025 uses the same opposite-product chart as Rule024. -/
def rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers with
    id := "integration.rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct"
    conditions := rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewritingOppositeProduct.conditions }

noncomputable def rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct_holds_complex :
    rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.conditions) (by decide) (by simp [rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers.heads])
    rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewritingOppositeProduct.withDefinedPowers_holds_complex

end OSR.Rubi
