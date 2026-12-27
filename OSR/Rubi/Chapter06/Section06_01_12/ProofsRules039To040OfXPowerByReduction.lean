module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.HyperbolicSine
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule039XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Section06_01_12.complex_add_one_ne_zero_of_exponent_gap

end

end OSR.Rubi
