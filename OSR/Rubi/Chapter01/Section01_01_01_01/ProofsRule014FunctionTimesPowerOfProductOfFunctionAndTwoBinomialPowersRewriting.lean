module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.RealLinePowerLaws
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas.PowerLaws
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ProportionalFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting with
  id := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "m"), .int (.var "mm"), .eq (.app2 .add (.var "m") (.var "mm")) (.int (0))] ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.body rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at doubled
  have rel := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at rel
  have negated := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[4] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at negated
  have guard := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at guard
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dbl : I.toInt? (env "n2")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : I.toInt? (env "mm")=some (-jm) := (I.toInt?_eq _ _).2 (by push_cast; rw [←vm]; linear_combination negated)
  have dblm : I.toInt? (2*env "m")=some (2*jm) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn,hm,hp,dbl,vn2,dblm] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  rw [zpow_two_mul_eq_sq z jn] at source ⊢
  have fac := quadratic_binomial_eq_const_mul_conjugates (env "a") (env "b") (env "c") (env "d") (z^jn)
  obtain ⟨neg,nz,dom,val⟩ := zpow_neg_mul_zpow_of_factorization (env "a") (env "c") (env "a"+env "b"*z^jn) (env "a"+ -(env "b"*z^jn)) (env "c"+env "d"*(z^jn)^2) jm branch (fun ha=> fac ha rel) (by grind) (by grind)
  simp only [zpow_neg] at val
  have middle : env "v" * ((env "a"+env "b"*z^jn)^jm)⁻¹ * (env "c"+env "d"*(z^jn)^2)^jm =
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm := by
    linear_combination (env "v")*val
  have inner_ne (h : jp<0) :
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm ≠ 0 := by
    rw [←middle]
    obtain ⟨⟨hv,ha⟩,hq⟩ := source.2 h
    exact mul_ne_zero (mul_ne_zero hv (inv_ne_zero ha)) hq
  simp only [ne_eq,mul_eq_zero,not_or,inv_eq_zero] at inner_ne
  rw [middle]
  grind

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Rubi 4.17.3.0 1.1.1.1 #14 with `a ≠ 0`. -/
def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant : CalculusRule :=
  { rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate with
    id := "integration.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant"
    conditions := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions ++ [.ne (.var "a") (.int 0)] }

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_real_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.Holds .real := fun env hcs =>
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents env fun c hc => hcs c (List.mem_append_left _ hc)

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_complex_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.Holds .complex := fun env hcs =>
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents env fun c hc => hcs c (List.mem_append_left _ hc)

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.conditions rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.body
      rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.result rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "m"))
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hk
  simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mm" = mm,
    env "n" = n, env "n2" = n2, env "p" = p, env "u" = u, env "v" = w at *
  subst hk
  obtain ⟨rfl, hq, -, -, hmm, -, ha⟩ := hcs
  obtain rfl : mm = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hmm
  simp only [K.pow_two] at hq
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have key : ∀ᶠ x in 𝓝 t, c ≠ 0 ∧ a + -(b * P.pow x n) ≠ 0 ∧
      P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k =
        P.pow c k * (P.pow a (2 * k))⁻¹ * P.pow (a + -(b * P.pow x n)) k := by
    filter_upwards [hN, hA, hC] with x h1 h2 h3
    have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
      have := L.pow_mul_int x n 2 h1
      rw [mul_comm]; exact_mod_cast this
    have h2' := K.ne_zero _ _ h2
    have h3' := K.ne_zero _ _ h3
    rw [hsq] at h3' ⊢
    rw [K.pow_int, K.pow_int, K.pow_int, K.pow_int,
      show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
    exact Toolkit.zpow_neg_mul_quadratic_zpow_of_conjugate k ha hq h2' h3'
  have h2k : P.powDefined a (2 * (k : 𝕜)) := by
    have := K.int_defined a (2 * k) ha
    rwa [Int.cast_mul, Int.cast_ofNat] at this
  have hc := key.self_of_nhds.1
  simp only [K.pow_neg_one]
  have hres : ∀ᶠ x in 𝓝 t, w * P.pow c k * (P.pow a (2 * k))⁻¹ *
      P.pow (a + -(b * P.pow x n)) k =
        w * P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k :=
    key.mono fun x h => by linear_combination (-w) * h.2.2
  refine ⟨⟨⟨⟨K.int_defined c k hc, h2k, Or.inl (L.pow_ne _ _ h2k)⟩, hN,
    key.mono fun x h => K.int_defined _ k h.2.1⟩, ?_⟩, fun Φ hΦ => ?_⟩
  · filter_upwards [hE, hres] with x h h'
    rwa [h']
  · rwa [hres.self_of_nhds] at hΦ

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_real : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_off_all_cuts : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Section01_01_01_01.PowerLaws.complex

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_complex : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_complex : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_real : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents
