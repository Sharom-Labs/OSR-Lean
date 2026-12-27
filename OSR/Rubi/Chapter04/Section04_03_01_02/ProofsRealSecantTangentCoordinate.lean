module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules007To031AndVersion4_16Rule027
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionValues

@[expose] public section
noncomputable section

/-! # The signed real tangent coordinate without factoring its positive quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTangentCoordinate

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def inv (u : Expr) := Expr.pow u (.int (-1))
def angle := add (.var "e") (mul (.var "f") (.var "x"))
def cosine := Expr.app1 .cos angle
def coord := Expr.app1 .tan angle
def scale (unitScale : Bool) := if unitScale then Expr.int 1 else .var "d"
def linear (t : Expr) := add (.var "a") (mul (.var "b") t)
def quadratic := add (.int 1) (.pow (.var "x") (.int 2))
def halfM := mul (.var "m") (inv (.int 2))
def signedScale (unitScale : Bool) := mul (scale unitScale) (mul cosine (inv (.app1 .abs cosine)))
def integrand (unitScale : Bool) :=
  mul (.pow (mul (scale unitScale) (.app1 .sec angle)) (.var "m")) (.pow (linear coord) (.var "n"))

def tangentChart (r : CalculusRule) (unitScale : Bool) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    x := "x"
    body := integrand unitScale
    conditions := [.ne (.var "f") (.int 0)]
    result := mul (mul (.pow (signedScale unitScale) (.var "m")) (inv (.var "f"))) (.var "I1")
    integrals := [("I1", mul (.pow quadratic (add halfM (.int (-1)))) (.pow (linear (.var "x")) (.var "n")))]
    substs := [("I1", coord)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent substitution with an unfactored positive quadratic and a local sign" }

def rootHalf := add (inv (.int 2)) (.int (-1))
def inverseRoot (u : Expr) := inv (.app2 .root u (.int 2))

def secantRootChart (r : CalculusRule) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    x := "x"
    body := mul (.app1 .sec angle) (inverseRoot (linear coord))
    conditions := [.ne (.var "f") (.int 0)]
    result := mul (mul (signedScale true) (inv (.var "f"))) (.var "I1")
    integrals := [("I1", mul (.pow quadratic rootHalf) (inverseRoot (linear (.var "x"))))]
    substs := [("I1", coord)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent substitution into the product of a linear and a positive quadratic root" }

end RealTangentCoordinate

open RealTangentCoordinate

private theorem signed_quadratic_power {d m s c σ : ℝ} (hc : c ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1)
    (hσ : σ * σ = 1) (habs : |c| = σ * c) (hV : RealPowerIsDefined (d * c⁻¹) m) :
    let Q := 1 + (s * c⁻¹) ^ 2
    0 < Q ∧ RealPowerIsDefined (d * σ) m ∧ c * |c|⁻¹ = σ ∧
      (d * c⁻¹) ^ m = (d * σ) ^ m * (Q ^ (m * (2 : ℝ)⁻¹ + -1) * Q) := by
  intro Q
  have hQ : Q = (c⁻¹) ^ 2 := by dsimp [Q]; field_simp; linarith
  have hp : 0 < Q := by rw [hQ]; positivity
  have hab : c * |c|⁻¹ = σ := by
    have ha : |c| ≠ 0 := abs_ne_zero.mpr hc
    rw [← div_eq_mul_inv]
    apply (div_eq_iff ha).mpr
    rw [habs, ← mul_assoc, hσ, one_mul]
  have hs : √Q = |c|⁻¹ := by rw [hQ, Real.sqrt_sq_eq_abs, abs_inv]
  have hbase : d * c⁻¹ = √Q * (d * σ) := by
    rw [hs, habs]
    have hσ0 := left_ne_zero_of_mul (hσ.trans_ne one_ne_zero)
    field_simp [hc, hσ0]
  have hS : 0 < √Q := Real.sqrt_pos.2 hp
  rw [hbase] at hV
  obtain ⟨hD, hpw⟩ := hV.const_mul (Or.inr hS)
  refine ⟨hp, hD, hab, ?_⟩
  have hsPow : (√Q) ^ m = Q ^ (m * (2 : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    congr 1
    ring
  rw [hbase, hpw, hsPow, Real.rpow_add hp, Real.rpow_neg_one]
  field_simp [hp.ne']

private theorem tangent_chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (unitScale : Bool) :
    (tangentChart r unitScale).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (tangentChart r unitScale).body := by
  let L := InterpretationLaws.realWithHeads E
  cases unitScale <;>
    (refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
      (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_)
  all_goals
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
    slope_values [tangentChart] at hc h0 ⊢
    simp only [integrand, coord, angle, linear, signedScale, scale, cosine, quadratic, halfM,
      RealTangentCoordinate.add, RealTangentCoordinate.mul, RealTangentCoordinate.inv, Bool.false_eq_true,
      ite_false, ite_true] at h0 ⊢
    slope_values [tangentChart] at hc h0 ⊢
    simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      realWithHeads_pow, pow_defined_iff_real, Real.rpow_neg_one, Real.rpow_two, one_mul] at h0 ⊢
  case' false => let d := env "d"
  case' true => let d : ℝ := 1
  all_goals
    generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    have hf : f ≠ 0 := hc
    have hcContinuous : ContinuousAt (fun x => Real.cos (e + f * x)) t := by fun_prop
    obtain ⟨σ, hσ, hsign⟩ := exists_sign_eventually_abs_eq_mul hcContinuous h0.1.1
    refine ⟨(d * σ) ^ m * f⁻¹, hsign.mono fun x ⟨hc0, habs⟩ hx => ?_⟩
    let z := e + f * x
    have hV : RealPowerIsDefined (d * (Real.cos z)⁻¹) m := by
      simpa [d, z, RealFunctions.sec, one_div] using hx.1.2
    obtain ⟨hQ, hD, hsign', hp⟩ := signed_quadratic_power hc0 (Real.sin_sq_add_cos_sq z) hσ habs hV
    have hb : Real.tan z = Real.sin z * (Real.cos z)⁻¹ := by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    rw [← hb] at hQ hp
    change Real.cos (e + f * x) * |Real.cos (e + f * x)|⁻¹ = σ at hsign'
    refine ⟨⟨hc0, FunctionHasDerivativeAt.tan L.fn hc0 rfl⟩, ⟨Or.inl hQ, hx.2.2⟩, ?_, ?_, ?_,
      mul_ne_zero hQ.ne' hf⟩
    · refine ⟨⟨⟨trivial, abs_ne_zero.mpr hc0⟩, ?_⟩, hf⟩
      simpa only [hsign', d, one_mul] using hD
    · simp only [hsign', d, one_mul]
    · let Q := 1 + Real.tan z ^ 2
      let U := a + b * Real.tan z
      have h : (d * σ) ^ m * f⁻¹ * (Q ^ (m * 2⁻¹ + -1) * U ^ n * (Q * f)) =
          (d * (Real.cos z)⁻¹) ^ m * U ^ n := by
        rw [hp]
        field_simp [hf]
        dsimp only [Q]
        ring
      simpa only [d, z, Q, U, hsign', RealFunctions.sec, one_div, one_mul] using h

private theorem secant_root_chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) :
    (secantRootChart r).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (secantRootChart r).body := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [secantRootChart, coord, angle, linear, signedScale, scale, cosine, quadratic, rootHalf, inverseRoot,
    RealTangentCoordinate.add, RealTangentCoordinate.mul, RealTangentCoordinate.inv, ite_true] at h0 ⊢
  slope_values [secantRootChart] at hc h0 ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, realWithHeads_pow,
    pow_defined_iff_real, Real.rpow_neg_one, Real.rpow_two, one_mul, intValue_real_two, true_and] at h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  have hf : f ≠ 0 := hc
  have hcos : ContinuousAt (fun x => Real.cos (e + f * x)) t := by fun_prop
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_eventually_abs_eq_mul hcos h0.1
  refine ⟨σ * f⁻¹, hsign.mono fun x ⟨hc0, habs⟩ hx => ?_⟩
  let z := e + f * x
  have hV : RealPowerIsDefined (1 * (Real.cos z)⁻¹) (1 : ℝ) :=
    .inr ⟨by simpa using hc0, 1, by norm_num⟩
  obtain ⟨hQ, _, hs, hp⟩ := signed_quadratic_power hc0 (Real.sin_sq_add_cos_sq z) hσ habs hV
  have hb : Real.tan z = Real.sin z * (Real.cos z)⁻¹ := by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  rw [← hb] at hQ hp
  simp only [one_mul, Real.rpow_one] at hp
  refine ⟨⟨hc0, FunctionHasDerivativeAt.tan L.fn hc0 rfl⟩, ⟨Or.inr (Or.inl hQ), hx.2.1.2, hx.2.2⟩,
    ⟨abs_ne_zero.mpr hc0, hf⟩, ?_, ?_, mul_ne_zero hQ.ne' hf⟩
  · change (Real.cos z * |Real.cos z|⁻¹) * f⁻¹ = σ * f⁻¹
    rw [hs]
  · let Q := 1 + Real.tan z ^ 2
    let S := (√(a + b * Real.tan z))⁻¹
    change (Real.cos z * |Real.cos z|⁻¹) * f⁻¹ * (Q ^ ((2 : ℝ)⁻¹ + -1) * S * (Q * f)) =
      RealFunctions.sec z * S
    rw [hs, RealFunctions.sec, one_div, hp]
    change σ * f⁻¹ * (Q ^ ((2 : ℝ)⁻¹ + -1) * S * (Q * f)) = σ * (Q ^ ((2 : ℝ)⁻¹ + -1) * Q) * S
    field_simp [hf]

/-- A signed real tangent chart leaves only powers of polynomials in the new integral. -/
def rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate : CalculusRule :=
  { tangentChart rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution true with
    id := "integration.rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate" }

def rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate_holds_real :
    rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact tangent_chart_holds E rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution true

private theorem real_instance_2 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then 4 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitutionRealTangentCoordinate]
  simp [tangentChart, integrand, scale, coord, angle, linear, RealTangentCoordinate.add,
    RealTangentCoordinate.mul, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow]
  norm_num [RealFunctions.sec, RealPowerIsDefined]

/-- A signed real tangent chart leaves only powers of polynomials in the new integral. -/
def rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate : CalculusRule :=
  { tangentChart rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting false with
    id := "integration.rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate" }

def rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate_holds_real :
    rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact tangent_chart_holds E rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting false

private theorem real_instance_7 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then -2 else if s = "n" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate]
  simp [tangentChart, integrand, scale, coord, angle, linear, RealTangentCoordinate.add,
    RealTangentCoordinate.mul, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow]
  norm_num [RealFunctions.sec, RealPowerIsDefined]

/-- A signed real tangent chart leaves only powers of polynomials in the new integral. -/
def rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate : CalculusRule :=
  { tangentChart rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewriting false with
    id := "integration.rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate" }

def rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate_holds_real :
    rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact tangent_chart_holds E rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewriting false

private theorem real_instance_22 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then 3 else if s = "n" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingRealTangentCoordinate]
  simp [tangentChart, integrand, scale, coord, angle, linear, RealTangentCoordinate.add,
    RealTangentCoordinate.mul, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow]
  norm_num [RealFunctions.sec, RealPowerIsDefined]

/-- The linear root and positive quadratic root both remain real throughout the source domain. -/
def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate : CalculusRule :=
  { secantRootChart rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution with
    id := "integration.rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate" }

def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate_holds_real :
    rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact secant_root_chart_holds E rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution

private theorem real_instance_4 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate
    let s : String → ℝ := fun s => if s = "e" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionRealTangentCoordinate, secantRootChart, coord, angle, linear, inverseRoot,
    RealTangentCoordinate.add, RealTangentCoordinate.mul, RealTangentCoordinate.inv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, intValue_real_two,
    intValue_real_neg_one]

end OSR.Rubi
