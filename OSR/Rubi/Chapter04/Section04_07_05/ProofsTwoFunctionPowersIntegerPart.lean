module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.Trigonometric

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def twoFunctionPowersIntegerPartResidual : Expr :=
  let U := Expr.fn "u" (.args [.var "x"])
  let V := Expr.fn "v" (.args [.var "x"])
  let W := Expr.fn "w" (.args [.var "x"])
  let p := Expr.var "p"
  let m := Expr.var "m"
  let n := Expr.var "n"
  let k := Expr.fn "k" (.args [p])
  .app2 .mul (.app2 .mul (.app2 .mul U
    (.pow (.app2 .mul (.pow V m) (.pow W n)) (.app2 .sub p k)))
    (.pow V (.app2 .mul m k))) (.pow W (.app2 .mul n k))

/-- Only the integer part of the outer exponent is distributed.
The remaining power keeps the original product as its base. -/
def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart : CalculusRule :=
  { rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting with
    id := "integration.rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart"
    result := .var "I1"
    integrals := [("I1", twoFunctionPowersIntegerPartResidual)] }

def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.heads : List HeadSemantics := []

private theorem integerPart_value (E : HeadInterpretation ℂ) {u v w m n p : ℂ} (j : ℤ)
    (hv : (PowerExtension.complexWithHeads E).powDefined v m)
    (hw : (PowerExtension.complexWithHeads E).powDefined w n)
    (hp : (PowerExtension.complexWithHeads E).powDefined (v ^ m * w ^ n) p) :
    (PowerExtension.complexWithHeads E).powDefined (v ^ m * w ^ n) (p - j) ∧
    (PowerExtension.complexWithHeads E).powDefined v (m * j) ∧
    (PowerExtension.complexWithHeads E).powDefined w (n * j) ∧
    u * (v ^ m * w ^ n) ^ (p - j) * v ^ (m * j) * w ^ (n * j) = u * (v ^ m * w ^ n) ^ p := by
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := v ^ m * w ^ n
  have ha : A ≠ 0 := K.ne_zero _ _ hp
  refine ⟨K.defined_of_eq_add_int (-j) hp (by push_cast; ring),
    ((InterpretationLaws.complexWithHeads E).alg.mul_int v m j hv).1,
    ((InterpretationLaws.complexWithHeads E).alg.mul_int w n j hw).1, ?_⟩
  rw [Complex.cpow_mul_int, Complex.cpow_mul_int]
  calc
    _ = u * (A ^ (p - j) * A ^ j) := by rw [mul_zpow]; dsimp [A]; ring
    _ = _ := by rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ ha, sub_add_cancel]

/-- Instance: `m=n=1, p=1/2`; the functions `u,k` are `1`, and `v,w` are `-1`. -/
theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.heads
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.heads], fun E _ env hc t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hk := hc (.int (.fn "k" (.args [.var "p"]))) (by simp [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting])
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, I, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_eq_some_iff] at hk
  obtain ⟨hk, j, hj⟩ := hk
  have step (z : ℂ) (hz : DefinedWithPowers I P (Function.update env "x" z)
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.body) :
      DefinedWithPowers I P (Function.update env "x" z) twoFunctionPowersIntegerPartResidual ∧
      evalWithPowers I P (Function.update env "x" z) twoFunctionPowersIntegerPartResidual =
      evalWithPowers I P (Function.update env "x" z)
        rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.body := by
    simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart,
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, twoFunctionPowersIntegerPartResidual,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Expr.closed, Bool.false_and, Bool.false_eq_true, false_and, false_or, and_true, true_and] at hz ⊢
    obtain ⟨hu, ⟨⟨hv, hm⟩, ⟨hw, hn⟩⟩, hp⟩ := hz
    rw [hj]
    obtain ⟨hd, hdv, hdw, he⟩ := integerPart_value E (u := E.fn "u" [z]) j hm hn hp
    exact ⟨⟨⟨⟨hu, ⟨⟨hv, hm⟩, ⟨hw, hn⟩⟩, hk.2, hd⟩, hv, hk.2, hdv⟩, hw, hk.2, hdw⟩, he⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    exact hF.mono fun z hz => (step z hz).1
  · intro Φ hΦ
    have d := hΦ ("I1", twoFunctionPowersIntegerPartResidual) (by simp [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart])
    change HasDerivAt (Φ "I1") (evalWithPowers I P (Function.update env "x" t) twoFunctionPowersIntegerPartResidual) t at d
    rw [(step t hF.self_of_nhds).2] at d
    exact ⟨.of_forall fun _ => trivial, by simpa [evalWithPowers,
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting,
      assignmentWithIntegralValues, Function.update_of_ne (by decide : "I1" ≠ "x")] using d⟩

/-- The residual integral has a value even with both individual bases on the cut. -/
theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart_instance :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun s _ => if s = "v" ∨ s = "w" then -1 else 1
      fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "p" then 2⁻¹ else 1
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update env "x" v)
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart.body ∧
      DefinedWithPowers I P (Function.update env "x" v) twoFunctionPowersIntegerPartResidual) := by
  dsimp only
  constructor
  · norm_num [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff]
    exact fun j hj => complex_half_ne_intCast j (by simpa only [one_div] using hj)
  · refine .of_forall fun v => ?_
    norm_num [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingIntegerPart, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting,
      twoFunctionPowersIntegerPartResidual, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, PowerExtension.complex, Function.update,
      Complex.mem_slitPlane_iff, Complex.cpow_one]
    exact ⟨1, by norm_num⟩

end OSR.Rubi
