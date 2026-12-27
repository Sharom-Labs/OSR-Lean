module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0)]
  priority := 13741
  description := "RUBI 4.1.0.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#15"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.body rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate])
  norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate])
  norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have intGuard0 : (m + n + 1 : ℤ) = 0 := by exact_mod_cast guard0
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" * (RealFunctions.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^m = (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" * (RealFunctions.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
  have dom1 : (env "b" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power1_1 : (env "b" * (Real.tan (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.tan (env "e" + (env "f" * t))))^n * (env "b" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.tan (env "e" + (env "f" * t)))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "b" * (Real.tan (env "e" + (env "f" * t))))^n = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm
  _root_.OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #15: closed form. -/
theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.conditions
      rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.body
      rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hn3 hb20 hb40 hb2c hb4c tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_complex : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.x rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.conditions rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.body rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.result
      rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.integrals rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0A : env "a" ≠ 0 := h0a
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.var (m := "a") (by decide) (by decide)) (.inv K (.var (m
      := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq u ▸ fun h => right_ne_zero_of_mul
      (K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))))) (by decide) hF) ((congrArg I.tan ((fr.arg _ (.update
      v)).2.trans (congrArg (fun w => env "e" + env "f" * w) (Function.update_self ..)))).trans h))
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.sec (P := P) A).square u hcos
    have hr0 : env "a" ≠ 0 := h0A
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), (env "a"), (1), (I.fn .sec)
      u, hr0, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨1, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .sec) u) ((I.fn .sec) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .sec) u) "x" = (I.fn .sec) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have g1 : (env "a" * (I.fn .sec) u) = N.monomial 1 0 0 1 := by simp [MonomialBases.monomial, ha, ht]
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = _ := (congrArg (fun w => (env "a" * (I.fn
      .sec) w)) hφ).trans g1
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K (evalWithPowers_mul_of_parameter_eq_one (hc _ (List.mem_of_getElem?
      (i := 7) rfl)) (by decide) vtan) hn (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (.pow K (.add_square_var K hy ⟨trivial, by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1)
      (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit 1))) (jn) (by
      ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution .real :=
  rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm_holds_complex : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm, rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm_holds_real : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm, rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm_holds_real_integer_exponents : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm, rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real_integer_exponents
