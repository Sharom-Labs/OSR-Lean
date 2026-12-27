module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate : CalculusRule := {rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion with
  id := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.id ++ "Nondegenerate", conditions := [.gt (.var "p") (.int (0)), .int (.var "n"), .gt (.int (0)) (.var "n")] ++ [.ne (.var "c") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux  : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.body rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.result rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "c" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  have pos : 0<env "p" := by
    have tmp := guards (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn] at hs
  have vn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vn];push_cast;ring)
  have sp : intValue? (env "p"+(-1:ℝ))=some (jp+(-1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vp];push_cast;ring)
  have ppos : 0<jp := by exact_mod_cast (show (0:ℝ)<jp by rwa [←vp])
  constructor
  · intro j mem
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul (((env "a")*((env "c")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((1:ℝ)*((env "c")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp]
        rw [Toolkit.zpow_succ_eq_mul (env "c"+env "d"*t) jn (by grind)]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "a"+env "b"*t^2) jp ppos]
        generalize (env "c"+env "d"*t)^jn = Wn
        generalize (env "a"+env "b"*t^2)^(jp+ -1) = Wp
        field_simp [nz, (show t≠0 by grind)]
        ring

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.Holds .real := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus

/-- `rubi1128r157` with the condition `b ≠ 0`. -/
def rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #157: splitting into two integrals. -/
theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-2)) = P.pow (c + d * t) n / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-2)) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1128r158` with the condition `b ≠ 0`. -/
def rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .gt (.var "m") (.int 1),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #158: splitting into two integrals. -/
theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hl1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + (-2)) = P.pow (e * t) m / (e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-2)) = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow (e * t) m = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #94: raising the exponent of `c + d x` and lowering that of `a + b x^2`. -/
theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.body
      rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.result rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hX⟩ := hF
  have ht := K.ne_zero_of_ne_zero_or_powDefined_neg_one hX.self_of_nhds
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a * c⁻¹)).add (h2.const_mul (-c⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one n hL0]
  generalize P.pow (c + d * t) n = V
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_complex : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_real : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real
