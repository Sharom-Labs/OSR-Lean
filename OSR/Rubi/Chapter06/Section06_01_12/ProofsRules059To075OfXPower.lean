module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Toolkit.HyperbolicSine
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open Calculus

def rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction : CalculusRule := { rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond with
  conditions := [(.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.variableExpression "n")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
set_option maxHeartbeats 1500000
local syntax "repair" term:max ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| repair $mode:term $r:ident $S:ident $C:ident $ds:ident $dc:ident $sgn:term [$defs,*]) => `(tactic|
  (intro env hc t hF
   let family : ℕ := $mode
   have G := hc
   norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Condition.Holds,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real] at G
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hp] at h
   have em := (intValue?_eq_some_iff _ _).mp hm
   have en := (intValue?_eq_some_iff _ _).mp hn
   have ep := (intValue?_eq_some_iff _ _).mp hp
   have hb : env "b" ≠ 0 := by tauto
   have hnpos : 0 < n := by exact_mod_cast (show (0:ℝ) < (n:ℝ) by grind)
   have hmn : n ≤ m := by
     have : (n:ℝ) < (m:ℝ)+1 := by grind
     exact Int.le_of_lt_add_one (by exact_mod_cast this)
   have hwide : family ≠ 2 → 2 * n ≤ m := by
     intro mode
     first
     | exact False.elim (mode (by decide))
     | have bound : (2:ℝ)*(n:ℝ) < (m:ℝ)+1 := by grind
       have lim : 2*n < m+1 := by exact_mod_cast bound
       omega
   have plus : family = 0 → 2 ≤ p := by
     intro mode
     first
     | omega
     | have bound : (1:ℝ) < (p:ℝ) := by grind
       have lim : (1:ℤ) < p := by exact_mod_cast bound
       omega
   have lower : family = 1 → p < -2 := by
     intro mode
     first
     | omega
     | have bound : (p:ℝ) < -1 := by grind
       have lim : p < -1 := by exact_mod_cast bound
       have nex : (p:ℝ) ≠ -2 := by grind
       have nexi : p ≠ -2 := by exact_mod_cast nex
       omega
   have nepm : env "p"+1 ≠ 0 := by
     first | (have h := plus (by decide); grind) | (have h := lower (by decide); grind) | grind
   have nzN : env "n" ≠ 0 := by grind
   have dm : ¬ m-n < 0 := by omega
   have dm1 : ¬ m-n+1 < 0 := by omega
   have dn : ¬ n < 0 := by omega
   have rd : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
   have r2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
   have iMN : intValue? (env "m" + -env "n") = some (m-n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have iMN1 : intValue? (env "m" + -env "n"+1) = some (m-n+1) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have iM2 : intValue? (env "m" + -(2*env "n")) = some (m-2*n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have iM21 : intValue? (env "m" + -(2*env "n")+1) = some (m-2*n+1) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have pp : intValue? (env "p"+1) = some (p+1) := (intValue?_eq_some_iff _ _).2 (by rw [ep]; push_cast; ring)
   have pp2 : intValue? (env "p"+2) = some (p+2) := (intValue?_eq_some_iff _ _).2 (by rw [ep]; push_cast; ring)
   have pm : intValue? (env "p"+ -1) = some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep]; push_cast; ring)
   have pm2 : intValue? (env "p"+ -2) = some (p-2) := (intValue?_eq_some_iff _ _).2 (by rw [ep]; push_cast; ring)
   have hs : ∀ᶠ x in 𝓝 t, p < 0 → $S (env "a"+env "b"*x^n) ≠ 0 := by
     filter_upwards [hF] with x hx
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp] at hx ⊢
     all_goals tauto
   constructor
   · intro i hi
     simp only [_root_.OSR.Toolkit.withNonzeroB,$defs,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     first | (rcases hi with h | h <;> subst i) | subst i
     all_goals
       filter_upwards [hs] with x hx
       try simp at hx
       norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,pp,pp2,pm2,iMN,iM2,dn,dm]
       all_goals first | (have h := plus (by decide); have j := hwide (by decide); grind) |
         (have j := hwide (by decide); grind) | grind
   intro Φ hΦ
   have P := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$defs,*])
   constructor
   · filter_upwards [hs] with x hx
     try simp at hx
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,assignmentWithIntegralValues,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,rd,r2,
       iMN1,iM21,pp,pp2,pm,dn,dm1,hb,nzN,nepm]
     all_goals first | (have h := plus (by decide); have j := hwide (by decide); grind) |
       (have h := lower (by decide); have j := hwide (by decide); grind) | grind
   have nR : (n:ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
   have ht := hs.self_of_nhds
   norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hn,hp,iMN,pp,pp2,pm2,hm] at P
   norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,assignmentWithIntegralValues,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,rd,r2,
     iMN1,iM21,pp,pp2,pm]
   simp only [em,en,ep]
   first
   | (have : family=2 := by decide
      have A := _root_.OSR.HyperbolicRepair.hasDerivAt_zpow_mul_hyperbolic_power $S $C $ds (env "a") (env "b") t m n p hnpos hmn (by by_cases h : p < 0; exact Or.inl (ht h); exact Or.inr (by omega))
      have neq : (p:ℝ)+1 ≠ 0 := by simpa [ep] using nepm
      have d := _root_.OSR.HyperbolicRepair.hasDerivAt_by_parts_of_one_residual (mul_ne_zero (mul_ne_zero hb nR) neq) A P
      convert d using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring)
   | (have sm := hwide (by decide)
      have I : ∀ z:ℝ, ($C z)^2=($S z)^2+$sgn := by
        intro z
        first | linear_combination Real.cosh_sq_sub_sinh_sq z | linear_combination -Real.cosh_sq_sub_sinh_sq z
      have Q := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$defs,*])
      norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hn,hp,iM2,pp2] at Q
      first
      | (have high := plus (by decide)
         have J := _root_.OSR.HyperbolicRepair.hasDerivAt_hyperbolic_boundary_terms $S $C $sgn $ds $dc I (env "a") (env "b") t m n p hnpos sm (Or.inr high)
         have pR : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
         have d := _root_.OSR.HyperbolicRepair.hasDerivAt_higher_power_from_boundary_terms (mul_ne_zero hb nR) pR J.1 J.2 P Q
         convert d using 1 <;> first | (funext x; simp only [mul_inv_rev,mul_pow,inv_pow]; ring) | ring)
      | (have low := lower (by decide)
         have J := _root_.OSR.HyperbolicRepair.hasDerivAt_hyperbolic_boundary_terms $S $C $sgn $ds $dc I (env "a") (env "b") t m n (p+2) hnpos sm (Or.inl (ht (by omega)))
         simp only [show p+2-1=p+1 by omega,add_sub_cancel_right,Int.cast_add,Int.cast_ofNat] at J
         have qR : (p:ℝ)+2 ≠ 0 := by exact_mod_cast (show p+2 ≠ 0 by omega)
         have q1 : (p:ℝ)+2-1 ≠ 0 := by exact_mod_cast (show p+2-1 ≠ 0 by omega)
         have d := _root_.OSR.HyperbolicRepair.hasDerivAt_lower_power_from_boundary_terms (mul_ne_zero hb nR) qR q1 (by norm_num : (($sgn) : ℝ)^2=1) J.1 J.2 P Q
         convert d using 1 <;> first | (funext x; simp only [mul_inv_rev,mul_pow,inv_pow]; ring) | ring))))

/-- `rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction with conditions := [(.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.variableExpression "n")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-1)))] }

theorem rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents : (Toolkit.withNonzeroB rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionWithoutImpliedConditions).Holds .real := by
  repair 2 rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionWithoutImpliedConditions Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionWithoutImpliedConditions, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond]

end

section
open OSR OSR.Calculus

def rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate : CalculusRule :=
  { rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction with
    id := "integration.rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate"
    conditions := [(.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.variableExpression "n")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-1)))] ++ [.ne (.var "b") (.int 0)] }

theorem rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.Holds .real := by
  intro env guards
  apply rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Condition.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.conditions rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.result rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf

theorem rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.conditions rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.result rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    ring_nf

theorem rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.conditions rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.result rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf

theorem rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.conditions rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.result rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    ring_nf

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.12 #55: splitting into two integrals. -/
theorem rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.conditions
      rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.result
      rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_real : rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_complex : rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule063XPowerTimesSinhOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.1.12 #56: splitting into two integrals. -/
theorem rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.conditions
      rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.result
      rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_real : rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_complex : rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule064XPowerTimesCoshOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.1.12 #67: raising `p` by 1. -/
theorem rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.body rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond,
    rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5, hb6⟩ := hF
  obtain ⟨ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n)) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp2 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp3 : P.pow t (m + (-n)) = P.pow t m * (P.pow t n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hb6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-n) + 1) = W3 at *
  generalize P.pow t (m + (-n)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

theorem rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_12Rule069XPowerTimesPowerOfLinearInSinhOfBinomialInLinearUnevaluated_holds_real : rubi06_01_12Rule069XPowerTimesPowerOfLinearInSinhOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_12Rule069XPowerTimesPowerOfLinearInSinhOfBinomialInLinearUnevaluated_holds_complex : rubi06_01_12Rule069XPowerTimesPowerOfLinearInSinhOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_12Rule070XPowerTimesPowerOfLinearInCoshOfBinomialInLinearUnevaluated_holds_real : rubi06_01_12Rule070XPowerTimesPowerOfLinearInCoshOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_12Rule070XPowerTimesPowerOfLinearInCoshOfBinomialInLinearUnevaluated_holds_complex : rubi06_01_12Rule070XPowerTimesPowerOfLinearInCoshOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution.x rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution.conditions rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution.body rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution.result
      rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution.integrals rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "u0" "u1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 2) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 1) rfl))
    fun env hc hb v => .mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 1) rfl))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    .of_linear_substitution (.var rfl) (by decide))))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution .real :=
  rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution.x rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution.conditions rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution.body rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution.result
      rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution.integrals rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "u0" "u1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 2) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 1) rfl))
    fun env hc hb v => .mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 1) rfl))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    .of_linear_substitution (.var rfl) (by decide))))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution .real :=
  rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.result
      rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)))))) (.var rfl) (by
    decide))

theorem rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .real :=
  rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule059XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.result
      rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 1) rfl)))
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)))))) (.var rfl) (by
    decide))

theorem rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .real :=
  rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule060XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction_holds_real : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReduction, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule075XPowerTimesPowerOfSinhOfBinomialTimesCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents
