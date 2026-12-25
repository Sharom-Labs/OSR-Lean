module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Toolkit.HyperbolicSine
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialSupport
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction : CalculusRule := { rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy with
  conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n"))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction : CalculusRule := { rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy with
  conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-2))), (.gt
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n"))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction : CalculusRule := { rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy with
  conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-2))), (.gt
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n"))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction : CalculusRule := { rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReductionCopy with
  conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "m"))) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n"))), (.ne (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (Toolkit.integerExpression 1)) (Toolkit.integerExpression
    0))] }

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
set_option maxHeartbeats 1300000
local syntax "descending" ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| descending $r:ident $s:ident $c:ident $ds:ident $dc:ident $sgn:term [$rules,*]) => `(tactic|
  (intro env hc t hF
   have gp := hc _ (show ($r).conditions[2]! ∈ ($r).conditions by simp [$rules,*])
   have gn := hc _ (show ($r).conditions[3]! ∈ ($r).conditions by simp [$rules,*])
   have gb := hc _ (show ($r).conditions[4]! ∈ ($r).conditions by simp [$rules,*])
   have gd := hc _ (show ($r).conditions[5]! ∈ ($r).conditions by simp [$rules,*])
   norm_num [$rules,*, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real] at gp gn gb gd
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hp] at h
   have em := (intValue?_eq_some_iff _ _).mp hm
   have en := (intValue?_eq_some_iff _ _).mp hn
   have ep := (intValue?_eq_some_iff _ _).mp hp
   have plen : (1:ℤ) < p := by exact_mod_cast (show (1:ℝ) < (p:ℝ) by linarith)
   let k := (p-2).toNat
   have pk : p = (k:ℤ)+2 := by dsimp [k]; omega
   have npos : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) by linarith)
   have msmall : (m:ℝ)< -1 := by
     have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ)≤n by omega)
     linarith
   have dm : (m:ℝ)+1≠0 := by linarith
   have dmn : (m:ℝ)+(n:ℝ)+1≠0 := by simpa [em,en] using gd
   have mneg : m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
   have ht := hF.self_of_nhds
   norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,mneg] at ht
   have tz : t ≠ 0 := by tauto
   have nt : ∀ᶠ x in 𝓝 t, x ≠ 0 := continuousAt_id.eventually_ne tz
   have pcast : env "p" = (k:ℝ)+2 := by rw [ep,pk]; push_cast; rfl
   have minus : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
   have two : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
   have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
   have mn1 : intValue? (env "m"+env "n"+1)=some (m+n+1) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have m2n : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have p1 : intValue? (env "p"+ -1)=some ((k:ℤ)+1) := (intValue?_eq_some_iff _ _).2 (by rw [pcast]; push_cast; ring)
   have p2 : intValue? (env "p"+ -2)=some (k:ℤ) := (intValue?_eq_some_iff _ _).2 (by rw [pcast]; push_cast; ring)
   have j0 : ¬ (k:ℤ)<0 := by omega
   have j1 : ¬ (k:ℤ)+1<0 := by omega
   have j2 : ¬ p<0 := by omega
   have ed : env "m"+1≠0 := by rwa [em]
   have edn : env "m"+env "n"+1≠0 := by rwa [em,en]
   constructor
   · intro i hi
     simp only [$rules,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     rcases hi with h | h <;> subst i <;> filter_upwards [nt] with x nx <;>
       norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,m2n,p2,j0,j2,nx]
   intro Φ hΦ
   have h1 := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$rules,*])
   have h2 := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$rules,*])
   constructor
   · filter_upwards [nt] with x nx
     norm_num [$rules,*,assignmentWithIntegralValues,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,m1,mn1,p1,minus,two,j1,j2,ed,edn,nx]
   have nat2 (z:ℝ) : z^p=z^(k+2) := by rw [pk]; exact zpow_natCast z (k+2)
   have nat1 (z:ℝ) : z^((k:ℤ)+1)=z^(k+1) := zpow_natCast z (k+1)
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hp,hn,m2n,p2,nat2] at h1 h2
   have ident : ∀ w:ℝ, ($c w)^2=($s w)^2+$sgn := by
     intro w
     first | linear_combination Real.cosh_sq_sub_sinh_sq w | linear_combination -Real.cosh_sq_sub_sinh_sq w
   have D := _root_.OSR.BoundsHyperbolic.hasDerivAt_power_mul_hyperbolic_power_twice_by_parts $s $c $sgn $ds $dc ident (env "a") (env "b") t m n k tz dm dmn _ _ h1 h2
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,m1,mn1,p1,minus,two,nat1,nat2]
   simp only [em,en,pcast] 
   convert D using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring))

theorem rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.Holds .real := by
  descending rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ) [rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReductionCopy]

end

section
open Calculus

def rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction : CalculusRule := { rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReductionCopySecond with
  conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "m"))) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n"))), (.ne (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (Toolkit.integerExpression 1)) (Toolkit.integerExpression
    0))] }

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
set_option maxHeartbeats 1300000
local syntax "descending" ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| descending $r:ident $s:ident $c:ident $ds:ident $dc:ident $sgn:term [$rules,*]) => `(tactic|
  (intro env hc t hF
   have gp := hc _ (show ($r).conditions[2]! ∈ ($r).conditions by simp [$rules,*])
   have gn := hc _ (show ($r).conditions[3]! ∈ ($r).conditions by simp [$rules,*])
   have gb := hc _ (show ($r).conditions[4]! ∈ ($r).conditions by simp [$rules,*])
   have gd := hc _ (show ($r).conditions[5]! ∈ ($r).conditions by simp [$rules,*])
   norm_num [$rules,*, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real] at gp gn gb gd
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hp] at h
   have em := (intValue?_eq_some_iff _ _).mp hm
   have en := (intValue?_eq_some_iff _ _).mp hn
   have ep := (intValue?_eq_some_iff _ _).mp hp
   have plen : (1:ℤ) < p := by exact_mod_cast (show (1:ℝ) < (p:ℝ) by linarith)
   let k := (p-2).toNat
   have pk : p = (k:ℤ)+2 := by dsimp [k]; omega
   have npos : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) by linarith)
   have msmall : (m:ℝ)< -1 := by
     have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ)≤n by omega)
     linarith
   have dm : (m:ℝ)+1≠0 := by linarith
   have dmn : (m:ℝ)+(n:ℝ)+1≠0 := by simpa [em,en] using gd
   have mneg : m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
   have ht := hF.self_of_nhds
   norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,mneg] at ht
   have tz : t ≠ 0 := by tauto
   have nt : ∀ᶠ x in 𝓝 t, x ≠ 0 := continuousAt_id.eventually_ne tz
   have pcast : env "p" = (k:ℝ)+2 := by rw [ep,pk]; push_cast; rfl
   have minus : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
   have two : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
   have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
   have mn1 : intValue? (env "m"+env "n"+1)=some (m+n+1) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have m2n : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
   have p1 : intValue? (env "p"+ -1)=some ((k:ℤ)+1) := (intValue?_eq_some_iff _ _).2 (by rw [pcast]; push_cast; ring)
   have p2 : intValue? (env "p"+ -2)=some (k:ℤ) := (intValue?_eq_some_iff _ _).2 (by rw [pcast]; push_cast; ring)
   have j0 : ¬ (k:ℤ)<0 := by omega
   have j1 : ¬ (k:ℤ)+1<0 := by omega
   have j2 : ¬ p<0 := by omega
   have ed : env "m"+1≠0 := by rwa [em]
   have edn : env "m"+env "n"+1≠0 := by rwa [em,en]
   constructor
   · intro i hi
     simp only [$rules,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     rcases hi with h | h <;> subst i <;> filter_upwards [nt] with x nx <;>
       norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,m2n,p2,j0,j2,nx]
   intro Φ hΦ
   have h1 := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$rules,*])
   have h2 := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$rules,*])
   constructor
   · filter_upwards [nt] with x nx
     norm_num [$rules,*,assignmentWithIntegralValues,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hm,hn,hp,m1,mn1,p1,minus,two,j1,j2,ed,edn,nx]
   have nat2 (z:ℝ) : z^p=z^(k+2) := by rw [pk]; exact zpow_natCast z (k+2)
   have nat1 (z:ℝ) : z^((k:ℤ)+1)=z^(k+1) := zpow_natCast z (k+1)
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,hp,hn,m2n,p2,nat2] at h1 h2
   have ident : ∀ w:ℝ, ($c w)^2=($s w)^2+$sgn := by
     intro w
     first | linear_combination Real.cosh_sq_sub_sinh_sq w | linear_combination -Real.cosh_sq_sub_sinh_sq w
   have D := _root_.OSR.BoundsHyperbolic.hasDerivAt_power_mul_hyperbolic_power_twice_by_parts $s $c $sgn $ds $dc ident (env "a") (env "b") t m n k tz dm dmn _ _ h1 h2
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,m1,mn1,p1,minus,two,nat1,nat2]
   simp only [em,en,pcast] 
   convert D using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring))

theorem rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.Holds .real := by
  descending rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ) [rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReductionCopySecond]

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

/-- `rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction with conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] }

theorem rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents : (Toolkit.withNonzeroB rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions).Holds .real := by
  repair 0 rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy]

/-- `rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction with conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-2))), (.gt
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] }

theorem rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents : (Toolkit.withNonzeroB rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions).Holds .real := by
  repair 1 rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy]

/-- `rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction with conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-2))), (.gt
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] }

theorem rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents : (Toolkit.withNonzeroB rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions).Holds .real := by
  repair 1 rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy]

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

def rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate : CalculusRule :=
  { rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction with
    id := "integration.rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate"
    conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)), (.gt (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)),
    (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] ++ [.ne (.var "b") (.int 0)] }

theorem rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.Holds .real := by
  intro env guards
  apply rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Condition.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

def rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate : CalculusRule :=
  { rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction with
    id := "integration.rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate"
    conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-2))), (.gt
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] ++ [.ne (.var "b") (.int 0)] }

theorem rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.Holds .real := by
  intro env guards
  apply rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Condition.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

def rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate : CalculusRule :=
  { rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction with
    id := "integration.rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate"
    conditions := [(Condition.int (Toolkit.variableExpression "m")), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-2))), (.gt
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))] ++ [.ne (.var "b") (.int 0)] }

theorem rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.Holds .real := by
  intro env guards
  apply rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionWithoutImpliedConditions_withNonzeroB_holds_real_integer_exponents env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Condition.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_neg_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_add_two
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_real_integer_exponents : rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_oneOverX rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body (rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions[0]! ∈ rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have gn := guards _ (show rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions[1]! ∈ rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have gnegative := guards _ (show rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions[2]! ∈ rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, FieldInterpretation.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions[3]! ∈ rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  simp [rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution, Defined, eval, FieldInterpretation.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

theorem rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_real_integer_exponents : rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_oneOverX rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body (rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions[0]! ∈ rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have gn := guards _ (show rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions[1]! ∈ rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have gnegative := guards _ (show rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions[2]! ∈ rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, FieldInterpretation.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions[3]! ∈ rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  simp [rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution, Defined, eval, FieldInterpretation.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9727
  description := "RUBI 6.1.12 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#41"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.conditions rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.body rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result) (rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : FieldInterpretation.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, derivativeExpr]
    have s0 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := zpow_succ_eq_zpow_mul_self _ _ (Or.inr (by omega))
    have s1 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,zpow_two_mul_sub_one_eq_mul] at ⊢
    generalize (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9728
  description := "RUBI 6.1.12 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:42" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#42"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.conditions rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.body rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.result rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.result) (rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : FieldInterpretation.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, derivativeExpr]
    have s0 : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) := zpow_succ_eq_zpow_mul_self _ _ (Or.inr (by omega))
    have s1 : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,zpow_two_mul_sub_one_eq_mul] at ⊢
    generalize (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.intValue_five _root_.OSR.Toolkit.intValue_six _root_.OSR.Toolkit.intValue_seven _root_.OSR.Toolkit.intValue_eight _root_.OSR.Toolkit.intValue_nine _root_.OSR.Toolkit.intValue_ten _root_.OSR.Toolkit.intValue_eleven _root_.OSR.Toolkit.intValue_twelve _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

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

theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.conditions rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.body rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.result rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℝ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Real.sinh (env "c" + env "d" * t ^ kn) = S
      generalize Real.cosh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_complex_integer_exponents : rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.conditions rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.body rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.result rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℂ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Complex.sinh (env "c" + env "d" * t ^ kn) = S
      generalize Complex.cosh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.conditions rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.result rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℝ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Real.hasDerivAt_cosh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Real.cosh (env "c" + env "d" * t ^ kn) = S
      generalize Real.sinh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_complex_integer_exponents : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.conditions rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.result rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℂ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Complex.hasDerivAt_cosh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Complex.cosh (env "c" + env "d" * t ^ kn) = S
      generalize Complex.sinh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.conditions rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.result rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.conditions rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.result rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.conditions rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.result rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.conditions rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.result rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section06_01_12.real_add_one_ne_zero_of_exponent_gap (m n : ℝ) (hm : ∃ k, FieldInterpretation.real.toInt? m = some k)
    (hn : ∃ k, FieldInterpretation.real.toInt? n = some k) (h1 : FieldInterpretation.real.lt 0 (2 * n))
    (h2 : FieldInterpretation.real.lt (2 * n) (1 + -m)) : m + 1 ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hj := (FieldInterpretation.real.toInt?_eq _ _).1 hj
  have h1 : (0 : ℝ) < 2 * n := h1
  have h2 : 2 * n < 1 + -m := h2
  intro h
  have h3 : (0 : ℝ) < j := by rw [← hj]; linarith
  have h4 : (j : ℝ) < 1 := by rw [← hj]; linarith
  have h3 : 0 < j := by exact_mod_cast h3
  have h4 : j < 1 := by exact_mod_cast h4
  omega

theorem Section06_01_12.complex_add_one_ne_zero_of_exponent_gap (m n : ℂ) (hm : ∃ k, FieldInterpretation.complex.toInt? m = some k)
    (hn : ∃ k, FieldInterpretation.complex.toInt? n = some k) (h1 : FieldInterpretation.complex.lt 0 (2 * n))
    (h2 : FieldInterpretation.complex.lt (2 * n) (1 + -m)) : m + 1 ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hj := (FieldInterpretation.complex.toInt?_eq _ _).1 hj
  obtain ⟨-, -, h1⟩ : (0 : ℂ).im = 0 ∧ (2 * n).im = 0 ∧ (0 : ℂ).re < (2 * n).re := h1
  obtain ⟨-, -, h2⟩ : (2 * n).im = 0 ∧ (1 + -m).im = 0 ∧ (2 * n).re < (1 + -m).re := h2
  intro h
  have hm : m = -1 := by linear_combination h
  subst hm hj
  norm_num at h1 h2
  have h3 : 0 < j := by exact_mod_cast h1
  have h4 : (j : ℝ) < 1 := by linarith
  have h4 : j < 1 := by exact_mod_cast h4
  omega

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.12 #27: rewriting as another integral. -/
theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.conditions
      rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.body rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.result
      rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_real : rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 6.1.12 #28: rewriting as another integral. -/
theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.conditions
      rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.result
      rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_real : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.12 #29: splitting into two integrals. -/
theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.conditions
      rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.result
      rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_real : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_complex : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.HoldsForAllExponents .complex :=
  rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 6.1.12 #30: splitting into two integrals. -/
theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.conditions
      rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.result
      rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_real : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_complex : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.HoldsForAllExponents .complex :=
  rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 6.1.12 #41: raising `p` by 2. -/
theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.body rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div
    (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.12 #42: raising `p` by 2. -/
theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.body rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add (((K.hasDerivAt_comp_div
    (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p * (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p * (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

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

theorem rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.12 #36: splitting into two integrals. -/
theorem rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.body rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy,
    rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + (-2)) :=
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
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p ^ 2 = 0 := by grind
  have hg4 : ¬n = 0 := by grind
  have hg5 : ¬p = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n))
    hb4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (fc.sinh _) (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n)) hd5.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p / (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p / (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 2 := by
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
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p = W3 at *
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

theorem rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.12 #43: splitting into two integrals. -/
theorem rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.body rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy,
    rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, hn1, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  have hg4 : ¬n ^ 2 = 0 := by grind
  have hg5 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n))
    hd4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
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
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.12 #44: splitting into two integrals. -/
theorem rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.body rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy,
    rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, hn1, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  have hg4 : ¬n ^ 2 = 0 := by grind
  have hg5 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n))
    hd4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p * (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p * (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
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
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.1.12 #37: splitting into two integrals. -/
theorem rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (hG : ∀ m n : 𝕜, (∃ k, I.toInt? m = some k) → (∃ k, I.toInt? n = some k) → I.lt 0 (2 * n) →
      I.lt (2 * n) (1 + -m) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.conditions
      rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.body rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.result
      rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2 * n) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (2) (0) (m + 2 * n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (1) (m + n + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬m + 1 = 0 := by exact hG _ _ hi1 hi2 ho1 ho2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hb4.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((((K.hasDerivAt_comp_div (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n))
    hd5.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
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
  have hp3 : P.pow t (m + n + 1) = P.pow t m * P.pow t n * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (1) (m + n + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + 2 * n) = P.pow t m * (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (2) (0) (m + 2 * n) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + n + 1) = W4 at *
  generalize P.pow t (m + 2 * n) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : m + n + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Section06_01_12.real_add_one_ne_zero_of_exponent_gap

theorem rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Section06_01_12.complex_add_one_ne_zero_of_exponent_gap

/-- 6.1.12 #38: splitting into two integrals. -/
theorem rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (hG : ∀ m n : 𝕜, (∃ k, I.toInt? m = some k) → (∃ k, I.toInt? n = some k) → I.lt 0 (2 * n) →
      I.lt (2 * n) (1 + -m) → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.conditions
      rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.body rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.result
      rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReductionCopySecond, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2 * n) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (2) (0) (m + 2 * n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (1) (m + n + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬m + 1 = 0 := by exact hG _ _ hi1 hi2 ho1 ho2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n)) hb4.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((((K.hasDerivAt_comp_div (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n))
    hd5.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p / (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p / (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + n + 1) = P.pow t m * P.pow t n * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (1) (m + n + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + 2 * n) = P.pow t m * (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (2) (0) (m + 2 * n) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + n + 1) = W4 at *
  generalize P.pow t (m + 2 * n) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : m + n + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_real : rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Section06_01_12.real_add_one_ne_zero_of_exponent_gap

theorem rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Section06_01_12.complex_add_one_ne_zero_of_exponent_gap

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.conditions rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.body rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.result rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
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
  have hp6 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b
      * x ^ k1)) (e := (k2 : 𝕜)) (r := I.fn .sinh (a + b * x ^ k1) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz4 : I.fn .sinh (a + b * x ^ k1) ^ (k2 - 1) = I.fn .sinh (a + b * x ^ k1) ^ k2
      * (I.fn .sinh (a + b * x ^ k1))⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b
      * x ^ k1)) (e := (k2 : 𝕜) + -1) (r := I.fn .sinh (a + b * x ^ k1) ^ k2 * (I.fn .sinh (a + b
      * x ^ k1))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hp8 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x ^ k1)) (e := (k2 : 𝕜) + -1
      * 1) (r := I.fn .sinh (a + b * x ^ k1) ^ k2 * (I.fn .sinh (a + b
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
  refine ⟨⟨⟨⟨hp2.1, L.sinh_defined _⟩, hp8.1⟩, hp2.1, L.cosh_defined _⟩, ⟨⟨⟨⟨hp2.1,
      L.sinh_defined _⟩, hp6.1⟩, hp3.1, hn1⟩, hn2⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx3 : I.fn .sinh (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize x ^ k1 = X1 at *
  generalize I.fn .sinh (a + b * X1) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize I.fn .cosh (a + b * X1) = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real := rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex := rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws InterpretationLaws.complex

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

theorem rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex := rubi06_01_12Rule034XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopySecond, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction_holds_real : rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule038XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction_holds_real : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule047XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction_holds_real : rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate) rfl []
    (by simp [rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReduction, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionCopy, Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.productExpression, Toolkit.sumExpression]) (by simp)
    rubi06_01_12Rule048XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate_holds_real_integer_exponents
