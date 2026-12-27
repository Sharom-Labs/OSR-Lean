module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules108To113OfXPowerBySubstitution
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.2 #3 when b n (p + 1) ≠ 0 -/
def rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7050
  description := "RUBI 1.1.3.2 #3 when b n (p + 1) ≠ 0"
  provenance := Section01_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#3"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.conditions rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.body
      rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain ⟨-, hFn, hFA⟩ := hF
  refine ⟨⟨⟨hFn, hFA.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨⟨hb, hn⟩, hp⟩⟩, ?_⟩
  convert (K.hasDerivAt_binomial_pow_sub_one hFn.self_of_nhds (K.defined_add_one hFA.self_of_nhds)).mul_const
    (P.pow (b * n * (p + 1)) (-1)) using 1
  simp only [add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_neg_one]
  generalize P.pow (a + b * P.pow t n) p = X at *
  generalize P.pow t (n - 1) = T at *
  field_simp

theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "a2"*env "b1")+(env "a1"*env "b2"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))) (by simp [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2n : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sgn : 2*jn<0 ↔ jn<0 := by omega
  have square (z:K) : z^(2*jn) = (z^jn)^2 := by rw [mul_comm,zpow_mul];norm_num
  have factor (z:K) : ((env "a1"*env "a2")+(env "b1"*env "b2"*(z^(2*jn))))=(env "a1"+(env "b1"*(z^jn)))*(env "a2"+(env "b2"*(z^jn))) := by
    rw [square]
    linear_combination -(z^jn)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,square] at hz
    normalise [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_zpow]
    ring

theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.Holds .real := rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.Holds .complex := rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.2 #3** with `b n (p + 1) ≠ 0`. -/
theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.conditions rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.body
      rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hbn : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
      (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hpq : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn : I.toInt? (env "n") = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hpq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ (k + 1) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, hkn] at h
    refine ⟨h.1, fun hq => ?_⟩
    have := h.2
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ (k + 1) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hbn]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.result =
        (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.body =
        t ^ k * (env "a" + env "b" * t ^ (k + 1)) ^ q := by
      simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate, eval, hkm, hkp, hkn]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.result) =
        fun w => (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) *
          (env "b" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ (k + 1) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ (k + 1))
        (env "b" * (((k + 1 : ℤ) : 𝕜) * t ^ (k + 1 - 1))) t :=
      ((hasDerivAt_zpow (k + 1) t hx).const_mul (env "b")).const_add (env "a")
    refine ((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hin).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn : env "n" = (k : 𝕜) + 1 := by
      rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]
    rw [hn, hpq] at hbn ⊢
    generalize t ^ k = X
    generalize (env "a" + env "b" * t ^ (k + 1)) ^ q = U
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbn]
    ring

theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase
  _root_.OSR.Toolkit.scaledMonomialPowerTimesScaledBinomialPower _root_.OSR.Toolkit.twoBinomialPowersWithPMinusOne _root_.OSR.Toolkit.xTimesBinomialPowerTimesReciprocalExponent
  _root_.OSR.Toolkit.aTimesNTimesPOverMPlusOnePlusNTimesP _root_.OSR.Toolkit.reciprocalOfMPlusOnePlusNTimesP _root_.OSR.Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne _root_.OSR.Toolkit.halfLogarithmOfSquare
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #1: `(a1 + b1 x^n)^p (a2 + b2 x^n)^p = (a1 a2 + b1 b2 x^(2 n))^p` when
`a2 b1 + a1 b2 = 0`. -/
theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (_ : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.body
      rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have h2n (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n * P.pow x n := by
    have := combine x n n 1 h h
    rwa [zpow_one, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this
  have hs (x : 𝕜) (h : P.powDefined x n) : a1 * a2 + b1 * b2 * P.pow x (2 * n) =
      (a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) := by
    rw [(h2n x h).2]
    linear_combination -P.pow x n * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x n) p h1 h2 hrel
  refine ⟨⟨hX, hN.mono fun x h => (h2n x h).1, (hN.and (hA.and hC)).mono fun x h =>
    (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1⟩, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hN.self_of_nhds, (hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm_holds_complex : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm_holds_real : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents
