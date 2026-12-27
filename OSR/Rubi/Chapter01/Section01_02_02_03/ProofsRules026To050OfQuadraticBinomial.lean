module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SampleValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.2.3 #69 fails over `ℝ` at `q = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion_not_holds_real : ¬rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion h (by simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, List.lookup])
    (fun s => if s = "q" then 1 / 2 else 1)
    (by real_defined [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus

/-- `rubi1223r23` with the condition `a ≠ 0`. -/
def rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction with
    id := rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #23: raising `p` by 1. -/
theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hn2, hl1, hi1, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hd1.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  grind

theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1223r24` with the condition `a ≠ 0`. -/
def rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction with
    id := rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #24: raising `p` by 1. -/
theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result
      rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1223r21` with the conditions `c ≠ 0`, `4 p + 1 ≠ 0` and `4 p + 3 ≠ 0`. -/
def rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction with
    id := rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .rat (.var "p"),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul
      (.int 4) (.var "p")) (.int 3)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #21: lowering `p` by 1. -/
theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hn2, ho1, -, -, hi1, hn3, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hba.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : 4 * p + 1 = w3 at *
  generalize hw4 : 4 * p + 3 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #71: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_real : rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting.conditions
    rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting.body rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting.result
      rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (Toolkit.base_ne_zero_of_neg_one_power id h)
  have hs := hp.mono fun x h => quartic_factors_pos_and_sqrt_mul_eq hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

/-- 1.2.2.3 #72: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real : rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions
    rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting.body rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting.result
      rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (Toolkit.base_ne_zero_of_neg_one_power id h)
  have hs := hp.mono fun x h => Section01_02_02_03.sqrt_factors_mul_eq_sqrt_quartic_binomial hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

theorem rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩,
    ⟨⟨⟨ha, h1⟩, ⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩,
    ⟨⟨⟨ha, h1⟩, ⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = r at *
  generalize I.root (a + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule050QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)), (.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 3)) (.int 0))]
    (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h1 := h (.rat (.var "p")) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h2 := h (.nint (.var "p")) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)), (.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 3)) (.int 0))]
    (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h1 := h (.rat (.var "p")) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h2 := h (.nint (.var "p")) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H7, Hr1, -⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨⟨H8, H9⟩, Hr1, H8, H9⟩, ⟨⟨Hr1,
      mul_ne_zero (by norm_num) (H7)⟩, mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule044QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H7, Hr1, -⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨⟨H8, H9⟩, Hr1, H8, H9⟩, ⟨⟨Hr1,
      mul_ne_zero (by norm_num) (H7)⟩, mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule046QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.3 #70, with -a c ≥ 0. -/
def rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "q"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202308
  description := "RUBI 1.2.2.3 #70"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:70" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#70"

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H5) (H7)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))))
  refine ⟨⟨⟨H6, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, H6, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn6⟩, (L.rootDefined_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
