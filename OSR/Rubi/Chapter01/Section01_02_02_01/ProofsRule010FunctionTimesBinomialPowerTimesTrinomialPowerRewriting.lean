module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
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

def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a") (.int (0))), .or (.int (.var "p")) (.gt (.var "d") (.int (0))), .or (.int (.var "p")) (.gt (.int (0)) (.var "c"))] ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.body rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have ud := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ud
  have ue := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[6] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ue
  have twon := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hp,(intValue?_eq_some_iff _ _).1 hq];push_cast;ring)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*(z^jn)+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [zpow_two_mul_eq_sq]
    simpa only [zero_mul,add_zero] using quadratic_eq_mul_linear_of_root (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := Section01_01_02_08.real_zpow_mul_zpow_of_factorization (w) _ _ _ jp jq fac (by grind) (by grind)
  grind

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section01_02_02_01.complex_sq_pos_and_neg_div_pos (a d s : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (hd : FieldInterpretation.complex.lt d 0) (hs : FieldInterpretation.complex.lt 0 s) :
    FieldInterpretation.complex.lt 0 (a ^ 2) ∧ FieldInterpretation.complex.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨d, hd', rfl⟩ : ∃ r : ℝ, r < 0 ∧ d = r := ⟨d.re, hd.2.2, Complex.ext rfl hd.1⟩
  obtain ⟨s, hs', rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r := ⟨s.re, hs.2.2, Complex.ext rfl hs.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.sq_pos_and_neg_div_pos_of_signs a d s ha' hd' hs'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact ⟨⟨rfl, Complex.ofReal_im _, h1⟩, ⟨rfl, Complex.ofReal_im _, h2⟩,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- A positive constant factor comes out of a power. -/
theorem Section01_02_02_01.real_pow_pos_mul (r z p : ℝ) (hr : FieldInterpretation.real.lt 0 r)
    (h : PowerExtension.real.powDefined (r * z) p) : PowerExtension.real.powDefined z p ∧
      PowerExtension.real.pow (r * z) p = PowerExtension.real.pow r p * PowerExtension.real.pow z p ∧
      PowerExtension.real.powDefined r⁻¹ (-p) ∧ PowerExtension.real.pow r⁻¹ (-p) = PowerExtension.real.pow r p := by
  simp only [FieldInterpretation.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem Section01_02_02_01.complex_pow_pos_mul (r z p : ℂ) (hr : FieldInterpretation.complex.lt 0 r)
    (h : PowerExtension.complex.powDefined (r * z) p) : PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.pow (r * z) p = PowerExtension.complex.pow r p * PowerExtension.complex.pow z p ∧
      PowerExtension.complex.powDefined r⁻¹ (-p) ∧
      PowerExtension.complex.pow r⁻¹ (-p) = PowerExtension.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerDerivativeLaws.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The factors of #10 over `ℝ`: `c / e^2 < 0`, so they cannot both be negative. -/
theorem Section01_02_02_01.real_pow_mul_of_linear_factors (a c d e y p : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (h1 : (∃ k, FieldInterpretation.real.toInt? p = some k) ∨ FieldInterpretation.real.lt 0 a)
    (h2 : (∃ k, FieldInterpretation.real.toInt? p = some k) ∨ FieldInterpretation.real.lt 0 d)
    (h3 : (∃ k, FieldInterpretation.real.toInt? p = some k) ∨ FieldInterpretation.real.lt c 0)
    (h : PowerExtension.real.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
    PowerExtension.real.powDefined (d + e * y) p ∧ PowerExtension.real.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
      PowerExtension.real.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
        PowerExtension.real.pow (d + e * y) p * PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
  have h0 := PowerDerivativeLaws.real.ne_zero _ _ h
  by_cases hk : ∃ k, FieldInterpretation.real.toInt? p = some k
  · obtain ⟨k, hk⟩ := hk
    obtain rfl := (FieldInterpretation.real.toInt?_eq _ _).1 hk
    refine ⟨PowerDerivativeLaws.real.int_defined _ k (left_ne_zero_of_mul h0),
      PowerDerivativeLaws.real.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
    simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · have ha := h1.resolve_left hk
    have hd1 := h2.resolve_left hk
    have hc := h3.resolve_left hk
    simp only [FieldInterpretation.real] at ha hd1 hc
    have hm : 0 < (d + e * y) * (a * d⁻¹ + c * e⁻¹ * y) :=
      h.resolve_right fun ⟨_, k, hk'⟩ => hk ⟨k, (FieldInterpretation.real.toInt?_eq _ _).2 hk'⟩
    have hz : 0 < d + e * y := by
      by_contra hz
      push Not at hz
      have e1 : a * d⁻¹ + c * e⁻¹ * y =
          a * d⁻¹ + (-c) * (e ^ 2)⁻¹ * d + (-c) * (e ^ 2)⁻¹ * (-(d + e * y)) := by
        field_simp; ring
      have h4 : 0 < (-c) * (e ^ 2)⁻¹ := mul_pos (by linarith) (by positivity)
      have : 0 ≤ a * d⁻¹ + c * e⁻¹ * y := by
        rw [e1]
        have := mul_nonneg h4.le (by linarith : 0 ≤ -(d + e * y))
        positivity
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    have hw := pos_of_mul_pos_right hm hz.le
    exact ⟨Or.inl hz, Or.inl hw, Real.mul_rpow hz.le hw.le⟩

omit [CharZero 𝕜] in
/-- #10: `a + b x^n + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 - b d e + a e^2 =
  0`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (split' : ∀ a c d e y p : 𝕜, d ≠ 0 → e ≠ 0 → ((∃ k, I.toInt? p = some k) ∨ I.lt 0 a) →
      ((∃ k, I.toInt? p = some k) ∨ I.lt 0 d) → ((∃ k, I.toInt? p = some k) ∨ I.lt c 0) →
      P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p →
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
      rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, h3, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split := fun y => split' a c d e y p hd he h1 h2 h3
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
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

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast Section01_02_02_01.real_pow_mul_of_linear_factors

/-- #10 over `ℂ`: at `a = d = n = u = 1`, `b = 2 i`, `c = -1`, `e = i`, `p = 1/2` and `q = 0`, the
  rule
claims `sqrt (z^2) = sqrt z * sqrt z` for `z = 1 + i x`, which fails at `z = -1 + i`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 2 * Complex.I else if s = "c" then -1 else
    if s = "e" then Complex.I else if s = "n2" then 2 else if s = "p" then 1 / 2 else
    if s = "q" then 0 else 1
  let t : ℂ := 1 + 2 * Complex.I
  have hI2 := Complex.I_mul_I
  have ht : t ≠ 0 := fun h => by simpa [t] using congrArg Complex.re h
  have hz : 1 + Complex.I * t = -1 + Complex.I := by simp only [t]; linear_combination 2 * hI2
  have hz0 : 1 + Complex.I * t ≠ 0 := fun h => by simpa [hz] using congrArg Complex.im h
  have hw : 1 + 2 * Complex.I * t + -t ^ 2 = -2 * Complex.I := by simp only [t]; ring
  have hcs : ∀ c ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨Or.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by linear_combination -2 * hI2⟩
  have hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.body := by
    simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
    have hc : ContinuousAt (fun x : ℂ => 1 + Complex.I * x) t := by fun_prop
    have hc' : ContinuousAt (fun x : ℂ => 1 + 2 * Complex.I * x + -x ^ 2) t := by fun_prop
    exact ⟨⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩,
      (hc.eventually_ne hz0).mono fun x h => Or.inr ⟨h, 0, by simp⟩⟩,
      ⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hx.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩,
      (hc'.eventually (Complex.isOpen_slitPlane.eventually_mem
        (by change 1 + 2 * Complex.I * t + -t ^ 2 ∈ _; rw [hw]; simp
          [Complex.mem_slitPlane_iff]))).mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" t) i.2) t := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" t)
      ((rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have h1 := hΦ _ List.mem_cons_self
  have hG := ((h env hcs t hF).2 Φ hΦ).2
  simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hG h1
  have he := hG.unique h1
  have hi : 1 + -(Complex.I ^ (-1 : ℂ) * t) = 1 + Complex.I * t := by
    rw [Complex.cpow_neg_one, Complex.inv_I]
    ring
  rw [hi, hw, hz, ← sq, Complex.cpow_ofNat_inv_pow] at he
  have hp : 0 ≤ ((-2 * Complex.I) ^ (2⁻¹ : ℂ)).re := by
    have ha : (Complex.log (-2 * Complex.I) * 2⁻¹).im = (-2 * Complex.I).arg / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
      ring
    rw [Complex.cpow_def_of_ne_zero (by simp), Complex.exp_re, ha]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [Complex.neg_pi_lt_arg (-2 * Complex.I)]
    · linarith [Complex.arg_le_pi (-2 * Complex.I)]
  rw [he] at hp
  norm_num at hp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents
