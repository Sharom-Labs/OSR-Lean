module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Toolkit.HyperbolicSine
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open Calculus

def rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction : CalculusRule := { rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond with
  conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n"))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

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

/-- `rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction with conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] }

theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents : (Toolkit.withNonzeroB rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions).Holds .real := by
  repair 0 rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond]

end

section
open OSR OSR.Calculus

def rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate : CalculusRule :=
  { rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction with
    id := "integration.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate"
    conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] ++ [.ne (.var "b") (.int 0)] }

theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.Holds .real := by
  intro env guards
  apply rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Condition.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.12 #35: splitting into two integrals. -/
theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.body rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond,
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p ^ 2 = 0 := by grind
  have hg4 : ¬n = 0 := by grind
  have hg5 : ¬p = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n))
    hb4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (fc.cosh _) (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hd5.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p / (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p / (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.conditions rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.body rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.result rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hz1 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := -(k1 : 𝕜)) (r := (x ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 H8 ⊢
  have hp6 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (a + b
      * x ^ k1)) (e := (k2 : 𝕜)) (r := I.fn .cosh (a + b * x ^ k1) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz4 : I.fn .cosh (a + b * x ^ k1) ^ (k2 - 1) = I.fn .cosh (a + b * x ^ k1) ^ k2
      * (I.fn .cosh (a + b * x ^ k1))⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (a + b
      * x ^ k1)) (e := (k2 : 𝕜) + -1) (r := I.fn .cosh (a + b * x ^ k1) ^ k2 * (I.fn .cosh (a + b
      * x ^ k1))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hp8 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (a + b * x ^ k1)) (e := (k2 : 𝕜) + -1
      * 1) (r := I.fn .cosh (a + b * x ^ k1) ^ k2 * (I.fn .cosh (a + b
      * x ^ k1))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp6.2, hp7.2, hp8.2]
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn1 : ((k1 : 𝕜) + -1 * 1) * (x ^ k1 * x⁻¹) ≠ 0 := by
    rw [show ((k1 : 𝕜) + -1 * 1) * (x ^ k1 * x⁻¹) = (((k1 : 𝕜) - 1)
        * x ^ k1) / (x) by (generalize x ^ k1 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))))
        ((L.pow.ne_zero _ _ H5))
  have hn2 : (k1 : 𝕜) + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  refine ⟨⟨⟨⟨hp2.1, L.cosh_defined _⟩, hp8.1⟩, hp2.1, L.sinh_defined _⟩, ⟨⟨⟨⟨hp2.1,
      L.cosh_defined _⟩, hp6.1⟩, hp3.1, hn1⟩, hn2⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx3 : I.fn .cosh (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize x ^ k1 = X1 at *
  generalize I.fn .cosh (a + b * X1) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize I.fn .sinh (a + b * X1) = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_real : rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .real := rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents
