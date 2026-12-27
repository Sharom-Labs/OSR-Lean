module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.SharedIntegrals

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def linearWeight : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
def tangentRoot : Expr := .app2 .root (.app2 .add (.var "a")
  (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)
def byPartsResult : Expr := .app2 .sub (.app2 .mul linearWeight (.var "I1"))
  (.app2 .mul (.var "d") (.var "I2"))

/-- Use one primitive of the unweighted radical in both terms of integration by parts.
No square roots of constant coefficients and no inverse-tangent cuts are needed. -/
def tangentRootByPartsVariant (r : CalculusRule) (id : String) (inverse : Bool) : CalculusRule :=
  { r with
    id := id
    shape := .antiderivShared
    result := byPartsResult
    integrals := [("I1", if inverse then .pow tangentRoot (.int (-1)) else tangentRoot), ("I2", .var "I1")] }

private theorem linearWeight_shared_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {H : Expr} {cs : List Condition} (hH : containsNoIntegral ["I1", "I2"] H = true) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs (.app2 .mul linearWeight H) byPartsResult
      [("I1",H), ("I2", .var "I1")] := by
  intro env _ t hF Φ hΦ
  let σ := assignmentWithIntegralValues env ["I1", "I2"] Φ "x"
  have hh := fun z => evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral (I := I) (P := P) hH env Φ z
  have w (z : 𝕜) : σ z "c" = env "c" ∧ σ z "d" = env "d" ∧ σ z "x" = z ∧
      σ z "I1" = Φ "I1" z ∧ σ z "I2" = Φ "I2" z := by simp [σ, assignmentWithIntegralValues]
  have d1 := hΦ ("I1",H) List.mem_cons_self
  have d2 := hΦ ("I2", .var "I1") (by simp)
  change HasDerivAt (Φ "I1") (evalWithPowers I P (σ t) H) t at d1
  rw [(hh t).1] at d1
  change HasDerivAt (Φ "I2") (σ t "I1") t at d2
  rw [(w t).2.2.2.1] at d2
  refine ⟨?_, .of_forall (fun _ => by simp [DefinedWithPowers, linearWeight, byPartsResult]), ?_⟩
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hF.mono fun z hz => (hh z).2.2 hz.2
    · obtain rfl := List.mem_singleton.1 hi
      exact .of_forall fun _ => trivial
  have dL := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  refine (((dL.fun_mul d1).sub (d2.const_mul (env "d"))).congr_of_eventuallyEq
    (.of_forall fun z => ?_)).congr_deriv ?_
  · obtain ⟨c,d,x,h1,h2⟩ := w z
    change evalWithPowers I P (σ z) byPartsResult = _
    simp only [byPartsResult, linearWeight, evalWithPowers, c, d, x, h1, h2, Pi.sub_apply]
  · simp only [linearWeight, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x")]
    ring

/-- `I1` is the unweighted primitive and `I2` is a primitive of `I1`. -/
def rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts : CalculusRule :=
  tangentRootByPartsVariant rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction
    "integration.rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts" false

def rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.heads : List HeadSemantics := []

/-- Instance: `a=c=d=f=1, b=i, e=x=0`. -/
theorem rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts_holds_complex :
    rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.heads], fun _ _ => linearWeight_shared_reduction (by decide)⟩

/-- `I1` is the unweighted primitive and `I2` is a primitive of `I1`. -/
def rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts : CalculusRule :=
  tangentRootByPartsVariant rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction
    "integration.rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts" false

def rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.heads : List HeadSemantics := []

/-- Instance: `a=b=c=d=f=1, e=x=0`. -/
theorem rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts_holds_complex :
    rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.heads], fun _ _ => linearWeight_shared_reduction (by decide)⟩

/-- `I1` is the unweighted primitive and `I2` is a primitive of `I1`. -/
def rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts : CalculusRule :=
  tangentRootByPartsVariant rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction
    "integration.rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts" true

def rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.heads : List HeadSemantics := []

/-- Instance: `a=b=c=d=f=1, e=x=0`. -/
theorem rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts_holds_complex :
    rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.heads], fun _ _ => linearWeight_shared_reduction (by decide)⟩

private theorem near_unit_tangent_root (b : ℂ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos v ≠ 0 ∧ 1 + b * Complex.tan v ∈ Complex.slitPlane := by
  have hc := Complex.continuous_cos.continuousAt (x := (0 : ℂ))
  have ht : ContinuousAt Complex.tan (0 : ℂ) := by
    unfold Complex.tan
    exact Complex.continuous_sin.continuousAt.div hc (by simp)
  exact (hc.eventually_ne (by simp)).and
    ((continuousAt_const.add (ht.const_mul b)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp)))

theorem rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts_instance :
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s = "e" then 0 else 1
    (∀ c ∈ rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
    (∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.body) := by
  dsimp only
  constructor
  · norm_num [rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat, Complex.I_sq]
  · filter_upwards [near_unit_tangent_root Complex.I] with v hv
    obtain ⟨hc, hr⟩ := hv

    simp [rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hc, hr, ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hr]

theorem rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts_instance :
    let env : String → ℂ := fun s => if s = "b" then 1 else if s = "e" then 0 else 1
    (∀ c ∈ rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
    (∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.body) := by
  dsimp only
  constructor
  · norm_num [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat, Complex.I_sq]
  · filter_upwards [near_unit_tangent_root 1] with v hv
    obtain ⟨hc, hr⟩ := hv
    simp only [one_mul] at hr

    simp [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hc, hr, ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hr]

theorem rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts_instance :
    let env : String → ℂ := fun s => if s = "b" then 1 else if s = "e" then 0 else 1
    (∀ c ∈ rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
    (∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.body) := by
  dsimp only
  constructor
  · norm_num [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat, Complex.I_sq]
  · filter_upwards [near_unit_tangent_root 1] with v hv
    obtain ⟨hc, hr⟩ := hv
    simp only [one_mul] at hr

    simp [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      intValue?_neg_one_complex, hc, hr, ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hr]

/-- The radicand stays positive near the common real instance at `x = 0`. -/
private theorem near_real_unit_tangent_root :
    ∀ᶠ v in 𝓝 (0 : ℝ), Real.cos v ≠ 0 ∧ 0 < 1 + Real.tan v := by
  have hc := Real.continuous_cos.continuousAt (x := (0 : ℝ))
  have ht : ContinuousAt Real.tan (0 : ℝ) := by
    rw [show Real.tan = Real.sin / Real.cos from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.continuousAt.div hc (by simp)
  exact (hc.eventually_ne (by simp)).and
    ((continuousAt_const.add ht).eventually (Ioi_mem_nhds (by simp)))

/-- The same integration-by-parts reduction over ℝ, with no additional restrictions. -/
theorem rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts_holds_real :
    rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.heads],
    fun _ _ => linearWeight_shared_reduction (by decide)⟩

/-- Real instance: `a = b = c = d = f = 1`, `e = x = 0`. -/
theorem rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts_real_instance :
    let env : String → ℝ := fun s => if s = "e" then 0 else 1
    (∀ c ∈ rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
    (∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts.body) := by
  dsimp only
  constructor
  · norm_num [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]
  · filter_upwards [near_real_unit_tangent_root] with v ⟨hc, hr⟩
    simp [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, hc, hr.le, Real.sqrt_ne_zero'.2 hr]

/-- The same integration-by-parts reduction over ℝ, with no additional restrictions. -/
theorem rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts_holds_real :
    rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.heads],
    fun _ _ => linearWeight_shared_reduction (by decide)⟩

/-- Real instance: `a = b = c = d = f = 1`, `e = x = 0`. -/
theorem rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts_real_instance :
    let env : String → ℝ := fun s => if s = "e" then 0 else 1
    (∀ c ∈ rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
    (∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts.body) := by
  dsimp only
  constructor
  · norm_num [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]
  · filter_upwards [near_real_unit_tangent_root] with v ⟨hc, hr⟩
    simp [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReductionByParts, tangentRootByPartsVariant,
      rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, hc, hr.le, Real.sqrt_ne_zero'.2 hr]

/-- The unweighted tangent root is real wherever the original integrand is defined. -/
def rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts : CalculusRule :=
  { tangentRootByPartsVariant rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction
      "integration.rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts" false with conditions := [] }

def rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts_holds_real :
    rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts.heads],
    fun _ _ => linearWeight_shared_reduction (by decide)⟩

/-- `a=b=c=d=f=1, e=x=0`: the derivative of the integrand is `3/2`. -/
private theorem tangent_root_by_parts_real_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionRealByParts, tangentRootByPartsVariant,
    rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]

end OSR.Rubi
