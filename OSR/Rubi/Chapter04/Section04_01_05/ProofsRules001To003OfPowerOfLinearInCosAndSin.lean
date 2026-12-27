module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule :=
  { rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm with
    id := rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.Holds .complex := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.body rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.result
  intro env guards t source
  have g := guards _ (show rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.conditions[0]! ∈ rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm,rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hb := guards (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hn := guards (.ne (.var "n") (.int 0)) (by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate])
  have h := source.self_of_nhds
  normalise [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm,Defined,Condition.Holds,eval,FieldInterpretation.complex] at g hb hd hn h
  obtain ⟨k,hk,_⟩ := h
  have hcast := (intValue?_eq_some_iff _ _).1 hk
  have hm : intValue? (env "n" + -1 : ℂ) = some (k-1) := (intValue?_eq_some_iff _ _).2 (by simp [hcast]; ring)
  let θ := env "c" + env "d"*t
  let B := env "a"*Complex.cos θ + env "b"*Complex.sin θ
  have circle := Complex.sin_sq_add_cos_sq θ
  have nz : B ≠ 0 := by
    intro hz
    unfold B at hz
    apply hb
    grobner
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm,IsDifferentiable,Expr.varList,Defined,eval,FieldInterpretation.complex,hk, hb,hd,hn,B,θ] at nz ⊢
    tauto
  · normalise [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.complex,hk,hb,hd,hn,B,θ] at nz ⊢
    tauto
  · normalise [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm,eval,derivativeExpr,FieldInterpretation.complex,hk,hm,B,θ]
    change B^k = _
    have pw : B^(k-1) = B^k * B⁻¹ := by rw [zpow_sub₀ nz, zpow_one, div_eq_mul_inv]
    simp only [B,θ] at pw nz
    rw [pw]
    generalize hs : Complex.sin (env "c" + env "d"*t) = S at * 
    generalize hc : Complex.cos (env "c" + env "d"*t) = C at *
    generalize hq : env "a"*C + env "b"*S = Q at *
    field_simp [nz,hb,hd,hn]
    grobner

end

section
open OSR OSR.Calculus

/-- `rubi415r3` with the condition `d ≠ 0`. -/
def rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction with
    id := rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 1)] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #3: lowering `n` by 2. -/
theorem rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.body
        rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate, rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, -, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_add ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hd1 hd2 h1 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #1: closed form. -/
theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.conditions
      rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hb1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_off_all_cuts : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_complex : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm, rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm_holds_complex : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm, rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction, rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate]) (by simp)
    rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_05Rule003PowerOfLinearInCosAndSinReduction, rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate]) (by simp)
    rubi04_01_05Rule003PowerOfLinearInCosAndSinReductionNondegenerate_holds_real.off_all_cuts_real
