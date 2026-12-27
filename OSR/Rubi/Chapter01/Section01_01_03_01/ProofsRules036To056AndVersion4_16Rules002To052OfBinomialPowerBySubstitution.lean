module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.SubstitutionRange
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.QuotientWeight
import OSR.Toolkit.RealRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_03_01Rule047TwoBinomialPowersRewriting.conditions rubi01_01_03_01Rule047TwoBinomialPowersRewriting.body rubi01_01_03_01Rule047TwoBinomialPowersRewriting.result rubi01_01_03_01Rule047TwoBinomialPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "a2"*env "b1")+(env "a1"*env "b2"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))) (by simp [rubi01_01_03_01Rule047TwoBinomialPowersRewriting])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_01Rule047TwoBinomialPowersRewriting,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_01Rule047TwoBinomialPowersRewriting,Defined,eval,hp] at H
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
    normalise [rubi01_01_03_01Rule047TwoBinomialPowersRewriting,Defined,eval,hn,hp,i2,i3,i4,h2n,square] at hz
    normalise [rubi01_01_03_01Rule047TwoBinomialPowersRewriting,Defined,eval,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_03_01Rule047TwoBinomialPowersRewriting,Defined,eval,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_zpow]

theorem rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_03_01Rule047TwoBinomialPowersRewriting.Holds .real := rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_03_01Rule047TwoBinomialPowersRewriting.Holds .complex := rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_03_01Rule056BinomialPowerSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_01Rule056BinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_01Rule056BinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_01Rule056BinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hq
  have neg : jq<0 := by
    have H := (guards (.gt (.int 0) (.var "q")) (by simp [rubi01_01_03_01Rule056BinomialPowerSubstitution])).2.2
    have H : env "q" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "q")=some (-jq) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rubi01_01_03_01Rule056BinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_01_03_01Rule056BinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [rubi01_01_03_01Rule056BinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
    all_goals aesop

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.conditions rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.body rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.result
      rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, Defined, eval, hkn, hkp] at h
    exact ⟨h.1 hneg, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, Defined]
  · simp only [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, eval, hnp, hmn, hkn, hkp]
    simpa using Toolkit.zpow_mul_add_mul_zpow_neg_zpow t (env "a") (env "b") n p ht0

theorem rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.Holds .real :=
  rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting.Holds .complex :=
  rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.1 #41: rewriting as the same integral. -/
theorem rubi01_01_03_01Rule038BinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule038BinomialPowerUnevaluated.conditions
      rubi01_01_03_01Rule038BinomialPowerUnevaluated.body rubi01_01_03_01Rule038BinomialPowerUnevaluated.result
      rubi01_01_03_01Rule038BinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule038BinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_01Rule038BinomialPowerUnevaluated_holds_real : rubi01_01_03_01Rule038BinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule038BinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_01Rule038BinomialPowerUnevaluated_holds_complex : rubi01_01_03_01Rule038BinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule038BinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.3.1 #2: rewriting as another integral. -/
theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.conditions
      rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.body rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.result
      rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.integrals rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, hn1, hri1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hba.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hba.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution_holds_real : rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus

/-- `rubi1131r4` with the condition `a ≠ 0`. -/
def rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_03_01Rule041BinomialPowerReduction with
    id := rubi01_01_03_01Rule041BinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.1 #4: raising `p` by 1. -/
theorem rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.conditions
      rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.body
        rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.result
      rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate, rubi01_01_03_01Rule041BinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_real : rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_complex : rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_03_01Rule001BinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The cube of `x^n`. -/
theorem Section01_01_03_01.pow_three_mul_eq_pow_cube {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (3 * n) = P.pow x n ^ 3 := by
  have := (combine x n n 2 h h).2
  rw [show n + n * ((2 : ℤ) : 𝕜) = 3 * n by push_cast; ring] at this
  rw [this]
  norm_cast
  ring

omit [CharZero 𝕜] in
/-- 1.1.3.1 #47: `(a1 + b1 x^n)^p (a2 + b2 x^n)^p = (a1 a2 + b1 b2 x^(2 n))^p` when
`a2 b1 + a1 b2 = 0`. -/
theorem rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule047TwoBinomialPowersRewriting.conditions rubi01_01_03_01Rule047TwoBinomialPowersRewriting.body
      rubi01_01_03_01Rule047TwoBinomialPowersRewriting.result rubi01_01_03_01Rule047TwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule047TwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p
    at *
  obtain ⟨hr, h1, h2⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hd (x : 𝕜) (h : P.powDefined x n) := Toolkit.pow_two_mul_eq_sq combine h
  have e1 (y : 𝕜) : (a1 + b1 * y) * (a2 + b2 * y) = a1 * a2 + b1 * b2 * y ^ 2 := by
    linear_combination y * hr
  have hp (x : 𝕜) (h3 : P.powDefined (a1 + b1 * P.pow x n) p)
      (h4 : P.powDefined (a2 + b2 * P.pow x n) p) := product a1 a2 b1 b2 (P.pow x n) p h1 h2 hr h3
        h4
  simp only [e1] at hp
  refine ⟨⟨hN.mono fun x h => (hd x h).1, ((hN.and hA).and hC).mono fun x h => ?_⟩, fun Φ h3 => ?_⟩
  · rw [(hd x h.1.1).2]
    exact (hp x h.1.2 h.2).1
  · convert h3 using 1
    rw [(hd t hN.self_of_nhds).2]
    exact (hp t hA.self_of_nhds hC.self_of_nhds).2.symm

theorem rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_real : rubi01_01_03_01Rule047TwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_complex : rubi01_01_03_01Rule047TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule047TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

omit [CharZero 𝕜] in
/-- 1.1.3.1 #56: the substitution `u = 1 / x`. -/
theorem rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_01Rule056BinomialPowerSubstitution.conditions rubi01_01_03_01Rule056BinomialPowerSubstitution.body
      rubi01_01_03_01Rule056BinomialPowerSubstitution.result rubi01_01_03_01Rule056BinomialPowerSubstitution.integrals rubi01_01_03_01Rule056BinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule056BinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hD⟩, hA⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have e1 (x : 𝕜) : P.pow x (-(k : 𝕜)) = P.pow x⁻¹ k := by
    rw [← Int.cast_neg, K.pow_int, K.pow_int, zpow_neg, inv_zpow]
  have hi {q : 𝕜 → Prop} (h : ∀ᶠ x in 𝓝 t, q x) : ∀ᶠ x in 𝓝 t⁻¹, q x⁻¹ :=
    (continuousAt_inv₀ (inv_ne_zero ht)).eventually (by rwa [inv_inv])
  have h0 : ∀ᶠ x in 𝓝 t⁻¹, x ≠ 0 := eventually_ne_nhds (inv_ne_zero ht)
  refine ⟨⟨(eventually_ne_nhds ht).mono fun v h => Or.inl h, ⟨⟨h0.mono fun x h => ?_,
    (hi hD).mono fun x h => ?_⟩, (hi hA).mono fun x h => ?_⟩,
      h0.mono fun x h => Or.inl (pow_ne_zero 2 h)⟩, fun Φ h1 => ?_⟩
  · exact_mod_cast K.int_defined x (-k) h
  · rwa [e1]
  · rwa [e1]
  · refine (h1.comp t (hasDerivAt_inv ht)).neg.congr_deriv ?_
    rw [e1, inv_inv]
    field_simp

theorem rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_real : rubi01_01_03_01Rule056BinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_off_all_cuts : rubi01_01_03_01Rule056BinomialPowerSubstitution.HoldsOffAllCuts .complex :=
  rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Rule056BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_off_all_cuts

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_01Rule036BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule036BinomialPowerSubstitution.x rubi01_01_03_01Rule036BinomialPowerSubstitution.conditions rubi01_01_03_01Rule036BinomialPowerSubstitution.body rubi01_01_03_01Rule036BinomialPowerSubstitution.result
      rubi01_01_03_01Rule036BinomialPowerSubstitution.integrals rubi01_01_03_01Rule036BinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide))⟩

theorem rubi01_01_03_01Rule036BinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule036BinomialPowerSubstitution .real :=
  rubi01_01_03_01Rule036BinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Rule036BinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule036BinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule036BinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

theorem rubi01_01_03_01Rule050TwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule050TwoBinomialPowersSubstitution.x rubi01_01_03_01Rule050TwoBinomialPowersSubstitution.conditions rubi01_01_03_01Rule050TwoBinomialPowersSubstitution.body rubi01_01_03_01Rule050TwoBinomialPowersSubstitution.result
      rubi01_01_03_01Rule050TwoBinomialPowersSubstitution.integrals rubi01_01_03_01Rule050TwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.app2
    _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide)) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide)))⟩

theorem rubi01_01_03_01Rule050TwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule050TwoBinomialPowersSubstitution .real :=
  rubi01_01_03_01Rule050TwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_01Rule050TwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule050TwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule050TwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate .real :=
  substitutionHoldsForAllExponents_of_factor_derivative_zero (by decide) fun env H₀ => by
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hn₀ : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "n") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have he : ((∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "p" = k) ∨
        env "a" < 0 ∧ 0 < env "b" := by
      have h := (RealRule.condition_or_neg_and_or_pos_iff (a := "a") (b := "b")).1
        ⟨H₀ _ (List.mem_of_getElem? (i := 3) rfl), H₀ _ (List.mem_of_getElem? (i := 4) rfl)⟩
      rw [RealRule.condition_not_odd_or_integer_iff (n := "n") (p := "p")] at h
      tauto
    have hp : (env "n")⁻¹ + env "p" = 0 := by
      have := (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      simp only [ConditionHoldsWithPowers, evalWithPowers, RealRule.real_extension_pow_eq_rpow, RealRule.small_int_casts_real, Real.rpow_neg_one, one_mul] at this
      simpa using this.2.2
    refine ⟨fun w => (env "n")⁻¹ * (w ^ (1 : ℝ) * (w ^ env "n") ^ env "p" * (w ^ (0 : ℝ))⁻¹), fun v
      => v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹, fun v hF => ?_⟩
    dsimp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    obtain ⟨k₁, k₂⟩ := hF
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    have hP' : v ^ env "n" ≠ 0 := RealRule.rpow_ne_zero (k₁.symm.imp_left And.right) hv
    have hP := RealRule.rpow_pos_or_integer_exponent_of_binomial (he.imp_left fun h => RealRule.rpow_pos_of_not_odd_exponent h k₁) hP' k₂
    have hQ : env "a" + env "b" * v ^ env "n" ≠ 0 := k₂.elim (fun h => h.ne') fun h => h.1
    obtain ⟨q₁, q₂⟩ := RealRule.quotient_power hP k₂
    have hy : v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹ ≠ 0 := mul_ne_zero hP'
      (inv_ne_zero hQ)
    have q₃ : (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) ^ env "p" ≠ 0 := fun h =>
      RealRule.rpow_ne_zero (hP.symm.imp_left And.right) hP' (by rw [← q₁, h, zero_mul])
    have hD := RealRule.hasStrictDerivAt_rpow_div_binomial (a := env "a") (b := env "b") (n := env "n") hv hQ
    have hD₀ : env "n" * v ^ env "n" * v⁻¹ * env "a" * ((env "a" + env "b" * v ^ env "n") ^ 2)⁻¹ ≠ 0
      := mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hn₀ hP') (inv_ne_zero hv)) ha₀) (inv_ne_zero (pow_ne_zero 2 hQ))
    have e₁ : 1 + -1 * env "b" * (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) = env "a" *
      (env "a" + env "b" * v ^ env "n")⁻¹ := by
      field_simp
      ring
    have h₁ : env "a" * (env "a" + env "b" * v ^ env "n")⁻¹ ≠ 0 := mul_ne_zero ha₀ (inv_ne_zero hQ)
    have k₃ : 0 < v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹ ∨ v ^ env "n" * (env "a" + env
      "b" * v ^ env "n")⁻¹ ≠ 0 ∧
        ∃ k : ℤ, env "p" + 1 = k := q₂.imp_right fun h => ⟨h.1, h.2.imp' (· + 1) fun k h => by
      rw [h]
      push_cast
      rfl⟩
    have h₂ : (0 : ℝ) = 1 + env "n" * env "p" := by
      field_simp at hp
      linarith
    rw [e₁, Real.rpow_add_one hy]
    refine ⟨RealRule.hasDerivAt_rpow_weight_zero hv hP' (by simp) h₂, ⟨k₁, k₁, hQ⟩, fun E hE hx => ?_,
      ⟨k₃, mul_ne_zero (mul_ne_zero q₃ hy) h₁⟩, _, hD, hD₀, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "n" (by decide) (by
      decide), hE "p" (by decide) (by decide)]
      refine ⟨⟨⟨⟨k₁, k₂⟩, ⟨k₁, k₁, hQ⟩, q₂⟩, hn₀⟩, ?_⟩
      rw [← q₁, Real.rpow_one, Real.rpow_zero]
      ring
    · rw [← q₁, Real.rpow_one, Real.rpow_zero]
      generalize (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) ^ env "p" = Z at *
      generalize (env "a" + env "b" * v ^ env "n") ^ env "p" = R at *
      generalize env "a" + env "b" * v ^ env "n" = Q at *
      have := hP'
      generalize v ^ env "n" = P at *
      field_simp

/-- The range of the rule is exact, for `b = 0` and `p = 0` too: with RUBI's test, `a ≠ 0`, and
`n ≠ 0`, it holds for these parameters only.  (For `b = 0` and `a < 0` it says nothing more: there
the integrand has no value if `p` is not an integer.) -/
theorem rubi01_01_03_01Rule039BinomialPowerSubstitution_holds_iff_exponents_in_range (env : String → ℝ)
    (H₀ : ∀ c ∈ rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate.conditions.take 3, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c)
    (hb₀ : env "b" ≠ 0 ∨ 0 < env "a") :
    SubstitutionHoldsAt FieldInterpretation.real PowerExtension.real "x" env rubi01_01_03_01Rule039BinomialPowerSubstitution.body rubi01_01_03_01Rule039BinomialPowerSubstitution.result
        rubi01_01_03_01Rule039BinomialPowerSubstitution.integrals rubi01_01_03_01Rule039BinomialPowerSubstitution.substs ↔
      ((∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "p" = k) ∨
        env "a" < 0 ∧ 0 < env "b" := by
  constructor
  · intro h
    by_contra hr
    simp only [not_or] at hr
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    obtain ⟨v, hv, h₁, h₂⟩ := RealRule.exists_rpow_neg_and_binomial_pos_of_odd (not_or.2 hr.1) ha₀ hb₀ hr.2.2
    have hd := SubstitutionHoldsAt.integrand_defined_at_substituted_point h (t := v) (by
      filter_upwards [RealRule.eventually_binomial_pos_of_odd (not_or.2 hr.1) hv h₂] with w hw
      dsimp only [rubi01_01_03_01Rule039BinomialPowerSubstitution]
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Function.update_self, Function.update_of_ne,
        true_and, ne_eq]
      exact ⟨hw.2.1, .inl hw.2.2⟩)
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
      RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, Function.update_self, Function.update_of_ne, true_and,
      and_true, ne_eq] at hd
    have hy := RealRule.rpow_div_binomial_neg h₁ h₂
    obtain ⟨i, hi⟩ := (hd.1.resolve_left hy.not_gt).2
    exact hr.2.1 ⟨i - 1, by push_cast; linarith⟩
  · intro h
    refine substitutionHoldsForAllExponents_iff.1 rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate_holds_real env fun c hc => ?_
    obtain ⟨h₁, h₂⟩ := (RealRule.condition_or_neg_and_or_pos_iff (a := "a") (b := "b")).2 (Or.imp_left
      (RealRule.condition_not_odd_or_integer_iff (n := "n") (p := "p")).2 (by tauto))
    simp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact H₀ _ (List.mem_of_getElem? (i := 0) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 1) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 2) rfl)
    · exact h₁
    · exact h₂

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_01Rule041BinomialPowerReduction_holds_complex : rubi01_01_03_01Rule041BinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_01Rule041BinomialPowerReduction, rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_01Rule041BinomialPowerReduction_holds_real : rubi01_01_03_01Rule041BinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_01Rule041BinomialPowerReduction, rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_03_01Rule041BinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_01Rule056BinomialPowerSubstitution) rfl []
    (by simp [rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution, rubi01_01_03_01Rule056BinomialPowerSubstitution]) (by simp)
    rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution_holds_real : rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_01Rule056BinomialPowerSubstitution) rfl []
    (by simp [rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution, rubi01_01_03_01Rule056BinomialPowerSubstitution]) (by simp)
    rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_01Rule056BinomialPowerSubstitution) rfl []
    (by simp [rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution, rubi01_01_03_01Rule056BinomialPowerSubstitution]) (by simp)
    rubi01_01_03_01Rule056BinomialPowerSubstitution_holds_real_integer_exponents
