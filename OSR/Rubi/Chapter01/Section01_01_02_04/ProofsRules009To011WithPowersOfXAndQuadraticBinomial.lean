module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.BinomialConditions
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate : CalculusRule := {rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.id ++ "Nondegenerate", conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))] ++ [Toolkit.bNonzeroOrMOneCondition]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.conditions rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.body rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.result rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.integrals rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval,assignmentWithSubstitutedIntegralValues]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    have good : env "b"≠0 ∨ j=0 := by
      have g := guards Toolkit.bNonzeroOrMOneCondition (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]); simp only [Condition.Holds,Defined,eval,true_and] at g
      rcases g with h|h
      · exact Or.inl (by simpa using h)
      · right
        have one : env "m"=1 := by simpa using h
        rw [val] at one
        have h1 : 2*j+1=1 := by exact_mod_cast one
        omega
    rcases hp : I.toInt? (env "p") with _|jp
    · have H := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,hp] at H
    rcases hq : I.toInt? (env "q") with _|jq
    · have H := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,hq] at H
    have plus : I.toInt? (env "p"+(env "m" + -1)*(2:K)⁻¹)=some (jp+j) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 half];push_cast;rfl)
    have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,hm,hp,hq,i2] at H
    have avoid : 2*j+1<0 → t≠0 := by tauto
    have nearP : ∀ᶠ u in 𝓝 (t^2), jp+j<0 → env "b"*u≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>env "b"*u) (by fun_prop)
      intro hj; by_cases h : jp<0
      · simp; tauto
      · have j0 : j<0 := by omega
        exact mul_ne_zero (good.resolve_right (by omega)) (pow_ne_zero _ (avoid (by omega)))
    have nearQ : ∀ᶠ u in 𝓝 (t^2), jq<0 → env "c"+env "d"*u≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>env "c"+env "d"*u) (by fun_prop)
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearP,nearQ] with u hu hv
      simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,im,hp,hq,plus,half]
      simp at hu;tauto
    · rcases good with b0|rfl
      · simplifyExpr [Defined,eval,im,half,b0,zpow_ne_zero j b0]
      · simplifyExpr [Defined,eval,im,half]
    · simpa [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,eval,i2,im,hp,hq,plus,hm,half] using Toolkit.square_substitution_integrand_factor (env "b") t ((env "c"+env "d"*t^2)^jq) j jp good avoid

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.Holds .real := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.Holds .complex := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus

/-- `rubi1124r28` with the condition `a ≠ 0`. -/
def rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #28: raising `m` by 4. -/
theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions
      rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result
      rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd3.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm
  _root_.OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution _root_.OSR.Toolkit.bNonzeroOrMOneCondition
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #11: the substitution `u = x^2` for an odd `m`. -/
theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.conditions
      rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.body
      rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.result rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.integrals
        rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain rfl : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * hk - (m - 1) * mul_inv_cancel₀ (two_ne_zero (α := 𝕜))
  rw [hk]
  simp only [K.pow_int] at *
  obtain ⟨⟨hX, hB⟩, hC⟩ := hF
  have hB0 := K.ne_zero _ _ hB.self_of_nhds
  have hb := left_ne_zero_of_mul hB0
  have ht : t ≠ 0 := fun h => hB0 (by simp [h])
  have hBk : P.powDefined (0 + b * t ^ 2) (p + k) := by
    simpa using K.shift_defined _ _ k hB.self_of_nhds
  have hBi : ∀ᶠ u in 𝓝 (t ^ 2), P.powDefined (b * u) (p + k) := by
    simpa using K.defined_affine_nhds hBk
  refine ⟨⟨hBi, K.defined_affine_nhds hC.self_of_nhds⟩, fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul (2 * b ^ k)⁻¹ using 1
  · rfl
  have hbk := zpow_ne_zero k hb
  rw [K.pow_add_int _ _ _ hB0, mul_zpow, zpow_add₀ ht, zpow_mul, zpow_one, zpow_ofNat]
  field_simp

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_off_all_cuts : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real.off_all_cuts_real
