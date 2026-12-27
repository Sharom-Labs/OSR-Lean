module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.Toolkit.Sine
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 12649
  description := "RUBI 4.1.3.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):9" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .real := by
  change AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring1)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring1)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx4 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[0]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[1]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[2]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[3]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have guard4 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[4]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have guard5 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[5]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  let S := Real.sin (env "e"+env "f"*t)
  let k := (env "B"*env "c"-env "A"*env "d") *
    (env "f"*((n:ℝ)+1)*((env "c")^2-(env "d")^2))⁻¹
  have hU : m<0 → env "a"+env "b"*Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hV : n<0 → env "c"+env "d"*Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have ha : (env "a")^2-(env "b")^2=0 := by linear_combination guard1
  have hb : env "b" ≠ 0 := by
    intro hz
    have hza : env "a" = 0 := by simpa [hz] using ha
    simp [hz,hza] at guard0
  have coeff : (((n:ℝ)+1)*((env "c")^2-(env "d")^2))*(env "b")*(env "A"+env "B"*S) -
      (env "B"*env "c"-env "A"*env "d") *
        ((-S)*(env "b")*(env "c"+env "d"*S)+(m:ℝ)*(env "a"-env "b"*S)*(env "c"+env "d"*S)+
          env "b"*env "d"*((n:ℝ)+1)*(1-S^2)) = 0 := by
    linear_combination (env "c"+env "d"*S)*guard4 +
      S*(env "b")*(env "B"*env "c"-env "A"*env "d")*(env "c"+env "d"*S)*guard3
  refine ⟨?_,?_⟩
  · filter_upwards [hF] with w hw
    norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at hw ⊢
    grind -ring
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result) =
        fun w => k * (Real.cos (env "e"+env "f"*w) * (env "a"+env "b"*Real.sin (env "e"+env "f"*w))^m *
          (env "c"+env "d"*Real.sin (env "e"+env "f"*w))^(n+1)) := by
      funext w
      norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, k, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun]
    apply ((hasDerivAt_linear_in_sine_power_primitive hU hV).const_mul k).congr_deriv
    norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
    rw [power_derivative_mul_one_sub_sq_eq_of_sq_eq_sq m ha hb]
    simp only [show Real.sin (env "e"+env "f"*t) = S from rfl]
    generalize (env "a"+env "b"*S)^m = P
    generalize (env "c"+env "d"*S)^n = Q
    dsimp only [k]
    simp only [sub_eq_add_neg, mul_inv_rev] at *
    field_simp [*]
    linear_combination -P*Q*coeff

set_option maxHeartbeats 1000000 in
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .complex := by
  change AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, FieldInterpretation.complex, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, FieldInterpretation.complex, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℂ) + 1) + -1) : ℂ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx1 : intValue? (((m:ℂ) + -1) : ℂ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring1)
  have idx2 : intValue? (((n:ℂ) + 1) : ℂ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring1)
  have idx3 : intValue? ((-1 + -1) : ℂ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx4 : intValue? ((2 + -1) : ℂ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx5 : intValue? ((m:ℂ) : ℂ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx6 : intValue? ((n:ℂ) : ℂ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx7 : intValue? (-1 : ℂ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx8 : intValue? (-2 : ℂ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx9 : intValue? (0 : ℂ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx10 : intValue? (1 : ℂ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx11 : intValue? (2 : ℂ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  have idx12 : intValue? (3 : ℂ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by ring1)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[0]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[1]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[2]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[3]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have guard4 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[4]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have guard5 := hcs (rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions[5]!) (by simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  let S := Complex.sin (env "e"+env "f"*t)
  let k := (env "B"*env "c"-env "A"*env "d") *
    (env "f"*((n:ℂ)+1)*((env "c")^2-(env "d")^2))⁻¹
  have hU : m<0 → env "a"+env "b"*Complex.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hV : n<0 → env "c"+env "d"*Complex.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have ha : (env "a")^2-(env "b")^2=0 := by linear_combination guard1
  have hb : env "b" ≠ 0 := by
    intro hz
    have hza : env "a" = 0 := by simpa [hz] using ha
    simp [hz,hza] at guard0
  have coeff : (((n:ℂ)+1)*((env "c")^2-(env "d")^2))*(env "b")*(env "A"+env "B"*S) -
      (env "B"*env "c"-env "A"*env "d") *
        ((-S)*(env "b")*(env "c"+env "d"*S)+(m:ℂ)*(env "a"-env "b"*S)*(env "c"+env "d"*S)+
          env "b"*env "d"*((n:ℂ)+1)*(1-S^2)) = 0 := by
    linear_combination (env "c"+env "d"*S)*guard4 +
      S*(env "b")*(env "B"*env "c"-env "A"*env "d")*(env "c"+env "d"*S)*guard3
  refine ⟨?_,?_⟩
  · filter_upwards [hF] with w hw
    norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at hw ⊢
    grind -ring
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w) rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result) =
        fun w => k * (Complex.cos (env "e"+env "f"*w) * (env "a"+env "b"*Complex.sin (env "e"+env "f"*w))^m *
          (env "c"+env "d"*Complex.sin (env "e"+env "f"*w))^(n+1)) := by
      funext w
      norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, k, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun]
    apply ((TrigComplexPrimitive.hasDerivAt_cos_mul_sine_linear_powers hU hV).const_mul k).congr_deriv
    norm_num [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
    rw [TrigComplexPrimitive.mul_zpow_pred_mul_one_sub_sq_eq m ha hb]
    simp only [show Complex.sin (env "e"+env "f"*t) = S from rfl]
    generalize (env "a"+env "b"*S)^m = P
    generalize (env "c"+env "d"*S)^n = Q
    dsimp only [k]
    simp only [sub_eq_add_neg, mul_inv_rev] at *
    field_simp [*]
    linear_combination -P*Q*coeff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.3.1 #9: closed form. -/
theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions
      rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body
      rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, he2, he3, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind

theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real : rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex : rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
