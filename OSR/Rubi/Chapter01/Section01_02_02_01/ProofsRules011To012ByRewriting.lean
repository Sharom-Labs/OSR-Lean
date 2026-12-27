module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting with
  id := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a") (.int (0))), .or (.int (.var "p")) (.gt (.var "d") (.int (0)))] ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep_real :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.body rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have ud := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[4] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ud
  have ue := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ue
  have twon := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hp,(intValue?_eq_some_iff _ _).1 hq];push_cast;ring)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [zpow_two_mul_eq_sq]
    simpa only [zero_mul,add_zero] using quadratic_eq_mul_linear_of_root (env "a") 0 (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := Section01_01_02_08.real_zpow_mul_zpow_of_factorization (w) _ _ _ jp jq fac (by grind) (by grind)
  grind

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem Section01_02_02_01.real_powDefined_factors_of_powDefined_mul (a c z p : ℝ) (ha : FieldInterpretation.real.lt 0 a) (hc : FieldInterpretation.real.lt 0 c)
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

theorem Section01_02_02_01.complex_powDefined_factors_of_powDefined_mul (a c z p : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: `a + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 + a e^2 = 0`. -/
theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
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
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.body
      rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.result rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split (y : 𝕜) (h : P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
    by_cases hk : ∃ k, I.toInt? p = some k
    · obtain ⟨k, hk⟩ := hk
      obtain rfl := (I.toInt?_eq _ _).1 hk
      have h0 := K.ne_zero _ _ h
      refine ⟨K.int_defined _ k (left_ne_zero_of_mul h0),
        K.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
      simp only [K.pow_int, mul_zpow]
    · have ha := h1.resolve_left hk
      have hd1 := h2.resolve_left hk
      have hc : c = -(a * e ^ 2 * (d ^ 2)⁻¹) := by field_simp; linear_combination hrel
      have e1 : a * d⁻¹ + c * e⁻¹ * y = a * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) := by
        rw [hc]; field_simp; ring
      have e2 : a * d⁻¹ + -(a * (d ^ 2)⁻¹) * (e * y) = a * d⁻¹ + c * e⁻¹ * y := by
        rw [hc]; field_simp
      rw [e1] at h
      obtain ⟨hq, d1, d2⟩ := factors a d (d + e * y) p ha hd1 h
      rw [← e1] at d2
      have h3 := (product d (a * d⁻¹) 1 (-(a * (d ^ 2)⁻¹)) (e * y) p (Or.inr hd1) (Or.inr hq)
        (by field_simp; ring) (by rwa [one_mul]) (by rwa [e2])).2
      rw [one_mul, e2] at h3
      exact ⟨d1, d2, h3⟩
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears Section01_02_02_01.real_powDefined_factors_of_powDefined_mul

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears Section01_02_02_01.complex_powDefined_factors_of_powDefined_mul

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.body rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.result rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨-, hq, ha, hd, -⟩ := hc
  obtain ⟨h1, h0⟩ := hF
  have h6 : a + c * x ^ 4 = a * ((1 + e * x ^ 2 * d⁻¹) * (1 + -1 * e * x ^ 2 * d⁻¹)) := by
    field_simp
    linear_combination x ^ 4 * hq
  rw [h6] at h1 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_mul_eq_root_mul_root _ _ ha h1
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_mul_of_positive_weighted_sum (1 + e * x ^ 2 * d⁻¹) (1 + -1 * e * x ^ 2 * d⁻¹) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  rw [h10, h12.2 h9] at h0 ⊢
  have h15 := left_ne_zero_of_mul h0
  have h16 := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h17 := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h18 : d + e * x ^ 2 = d * I.root (1 + e * x ^ 2 * d⁻¹) 2 ^ 2 := by
    rw [L.root_sq _ h13]; field_simp
  rw [h18]
  exact ⟨⟨⟨hd, h13⟩, ⟨hd, h14⟩, h17⟩, ⟨(L.root_of_pos a ha).1, h15⟩, by field_simp⟩

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real : rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex : rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
