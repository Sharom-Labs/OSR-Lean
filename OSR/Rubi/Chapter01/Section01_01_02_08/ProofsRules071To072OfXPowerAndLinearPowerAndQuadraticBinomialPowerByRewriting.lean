module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.Toolkit.IntegerPowerProducts
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "a") (.int (0)), .gt (.var "c") (.int (0))] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have ud := gs rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ud
  have cpos := gs rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at cpos
  have uc := ne_of_gt cpos
  rcases hm : intValue? (env "m") with _|jm
  · project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hn,hp] at source
  have hsum : intValue? (env "n"+env "p")=some (jn+jp) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hn,(intValue?_eq_some_iff _ _).1 hp];push_cast;ring)
  project [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hn,hp,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*z^2)=((env "c")+(env "d")*z)*((env "a")*(env "c")⁻¹+(env "b")*(env "d")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using quadratic_eq_mul_linear_of_root (env "a") 0 (env "b") (env "c") (env "d") z uc ud (by linear_combination rel)
  rw [add_comm jn jp]
  obtain ⟨nd,nr,val⟩ := Section01_01_02_08.real_zpow_mul_zpow_of_factorization ((env "e"*z)^jm) _ _ _ jp jn fac (by grind) (by grind)
  grind

theorem rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem Section01_01_02_08.real_powDefined_factors_of_powDefined_mul (a c z p : ℝ) (ha : FieldInterpretation.real.lt 0 a) (hc : FieldInterpretation.real.lt 0 c)
    (h : PowerExtension.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    FieldInterpretation.real.lt 0 (a * c⁻¹) ∧ PowerExtension.real.powDefined z p ∧
      PowerExtension.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [FieldInterpretation.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem Section01_01_02_08.complex_powDefined_factors_of_powDefined_mul (a c z p : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (hc : FieldInterpretation.complex.lt 0 c)
    (h : PowerExtension.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    FieldInterpretation.complex.lt 0 (a * c⁻¹) ∧ PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

omit [CharZero 𝕜] in
/-- Release #72: `a + b x^2 = (c + d x) (a / c + b x / d)` when `b c^2 + a d^2 = 0`, `a > 0` and
`c > 0`. -/
theorem rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (irrefl : ¬I.lt 0 0)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body
      rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, ha, hc, hd⟩ := hcs
  have hc0 : c ≠ 0 := fun h => irrefl (h ▸ hc)
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  have hb : b = -(a * d ^ 2 * (c ^ 2)⁻¹) := by field_simp; linear_combination hrel
  have eA (x : 𝕜) : a + b * x ^ 2 =
      (c + d * x) * (a * (c ^ 2)⁻¹ * (2 * c - (c + d * x))) := by rw [hb]; field_simp; ring
  have eB (x : 𝕜) : a * c⁻¹ + b * d⁻¹ * x = a * (c ^ 2)⁻¹ * (2 * c - (c + d * x)) := by
    rw [hb]; field_simp; ring
  have eP (x : 𝕜) : a * c⁻¹ + -(a * (c ^ 2)⁻¹) * (d * x) =
      a * (c ^ 2)⁻¹ * (2 * c - (c + d * x)) := by field_simp; ring
  have hf (x : 𝕜) (h : P.powDefined (a + b * x ^ 2) p) := factors a c (c + d * x) p ha hc (eA x ▸ h)
  have hs (x : 𝕜) (h₁ : P.powDefined (c + d * x) n) (h₂ : P.powDefined (a + b * x ^ 2) p) := by
    simpa using combine _ n p 1 h₁ (hf x h₂).2.1
  simp only [eB] at *
  refine ⟨⟨⟨hX, (hC.and hA).mono fun x h => (hs x h.1 h.2).1⟩, ⟨Or.inl hc0, Or.inl hd⟩,
    hA.mono fun x h => (hf x h).2.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  obtain ⟨hac, d1, d2⟩ := hf t hA.self_of_nhds
  have h := (product c (a * c⁻¹) 1 (-(a * (c ^ 2)⁻¹)) (d * t) p (Or.inr hc) (Or.inr hac)
    (by field_simp; ring) (by rwa [one_mul]) (by rwa [eP])).2
  rw [one_mul, eP] at h
  rw [(hs t hC.self_of_nhds hA.self_of_nhds).2, eA, h]
  ring

theorem rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    (by simp [FieldInterpretation.real]) Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears Section01_01_02_08.real_powDefined_factors_of_powDefined_mul

theorem rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    (by simp [FieldInterpretation.complex]) Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears Section01_01_02_08.complex_powDefined_factors_of_powDefined_mul

theorem rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : c ^ (2 * k1) = (c ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * (k1 : 𝕜)) (r := (c ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -(b * c ^ 2) / d ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * b ^ k1
      * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹) k1 (H5)
      (by ring) (by
      rw [show -(b * c ^ 2) / d ^ 2 = (-1 : 𝕜) * b * c ^ (2 : ℤ) * d ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul c, ← zpow_mul d,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (c + d
      * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (b ^ k1
      * (-c + d * x) ^ k1 * (c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : c + -1 * d * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c + -1 * d * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-c + d
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show c + -1 * d * x = (-1 : 𝕜) * (-c + d * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : (-1 : 𝕜) ^ k1 * b ^ k1 * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * b ^ k1 * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * b ^ k1
        * (c ^ k1) ^ 2) / ((d ^ k1) ^ 2) by (generalize d ^ k1 = X7 at *; generalize b ^ k1 = X6 at *; generalize (-1 : 𝕜) ^ k1 = X5 at *; generalize c ^ k1 = X4 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H6))) (pow_ne_zero _ (zpow_ne_zero k1 H3))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨⟨H8, hp4.1⟩, hp5.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1, hp3.1, hn4⟩,
      ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
    have hx5 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (e * x) m = X1 at *
    generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
    generalize (c + d * x) ^ k1 = X3 at *
    generalize c ^ k1 = X4 at *
    generalize b ^ k1 = X6 at *
    generalize d ^ k1 = X7 at *
    generalize (-c + d * x) ^ k1 = X8 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
    have hx5 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (e * x) m = X1 at *
    generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
    generalize (c + d * x) ^ k1 = X3 at *
    generalize c ^ k1 = X4 at *
    generalize b ^ k1 = X6 at *
    generalize d ^ k1 = X7 at *
    generalize (-c + d * x) ^ k1 = X8 at *
    field_simp

theorem rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
