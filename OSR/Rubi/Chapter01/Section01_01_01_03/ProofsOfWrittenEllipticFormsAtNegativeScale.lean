module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Negative real scales in the printed elliptic primitives -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem affine_positive_near {c t : ℝ} (h : 0 < c + t) : ∀ᶠ v in 𝓝 t, 0 < c + v :=
  (show ContinuousAt (fun v : ℝ => c + v) t by fun_prop).eventually (lt_mem_nhds h)

/-- The written elliptic primitive with its numerical selectors. -/
def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:46"
    offCutReal := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
    conditions := [.gt (.var "c") (.int 0),
      .gt (.var "e") (.int 0),
      .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- At `x = 1` the source is regular, but the fixed real radicand `-b/d = -1` is negative. -/
theorem rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" ∨ s = "e" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hv : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    filter_upwards [hv, affine_positive_near (c := 1) (t := 1) (by norm_num),
      affine_positive_near (c := 2) (t := 1) (by norm_num)] with v hv h1 h2
    real_defined [r, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h1, h2, h2.ne', Real.sqrt_pos.2 h2, hv.ne', h1.ne', h2.ne']
  · real_defined [r, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The written elliptic primitive with its numerical selectors. -/
def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:41"
    offCutReal := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
    conditions := [.gt (.var "c") (.int 0),
      .gt (.var "e") (.int 0),
      .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- At `x = 1` the source is regular, but the fixed real radicand `-b/d = -1` is negative. -/
theorem rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" ∨ s = "e" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hv : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    filter_upwards [hv, affine_positive_near (c := 1) (t := 1) (by norm_num),
      affine_positive_near (c := 2) (t := 1) (by norm_num)] with v hv h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h1, h2, h2.ne', Real.sqrt_pos.2 h2, hv.ne', h1.ne', h2.ne']
  · real_defined [r, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The written elliptic primitive with its numerical selectors. -/
def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:47"
    offCutReal := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
    conditions := [.gt (.var "c") (.int 0),
      .gt (.var "e") (.int 0),
      .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- At `x = 1` the source is regular, but the fixed real radicand `-b/d = -1` is negative. -/
theorem rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" ∨ s = "e" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hv : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    filter_upwards [hv, affine_positive_near (c := 1) (t := 1) (by norm_num),
      affine_positive_near (c := 2) (t := 1) (by norm_num)] with v hv h1 h2
    real_defined [r, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h1, h2, h2.ne', Real.sqrt_pos.2 h2, hv.ne', h1.ne', h2.ne']
  · real_defined [r, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The written elliptic primitive with its numerical selectors. -/
def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:42"
    offCutReal := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
    conditions := [.gt (.var "c") (.int 0),
      .gt (.var "e") (.int 0),
      .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- At `x = 1` the source is regular, but the fixed real radicand `-b/d = -1` is negative. -/
theorem rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" ∨ s = "e" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hv : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    filter_upwards [hv, affine_positive_near (c := 1) (t := 1) (by norm_num),
      affine_positive_near (c := 2) (t := 1) (by norm_num)] with v hv h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h1, h2, h2.ne', Real.sqrt_pos.2 h2, hv.ne', h1.ne', h2.ne']
  · real_defined [r, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The written elliptic primitive with its numerical selectors. -/
def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:52"
    offCutReal := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
    conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
      .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1))))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm.heads

/-- At `x = 1` the source is regular, but the fixed real radicand `-b/d = -1` is negative. -/
theorem rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" ∨ s = "e" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hv : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    filter_upwards [hv, affine_positive_near (c := 1) (t := 1) (by norm_num),
      affine_positive_near (c := 2) (t := 1) (by norm_num)] with v hv h1 h2
    real_defined [r, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h1, h2, h2.ne', Real.sqrt_pos.2 h2, hv.ne', h1.ne', h2.ne']
  · real_defined [r, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The written elliptic primitive with its numerical selectors. -/
def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:46"
    offCutReal := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
    conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
      .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1))))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm.heads

/-- At `x = 1` the source is regular, but the fixed real radicand `-b/d = -1` is negative. -/
theorem rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" ∨ s = "e" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hv : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    filter_upwards [hv, affine_positive_near (c := 1) (t := 1) (by norm_num),
      affine_positive_near (c := 2) (t := 1) (by norm_num)] with v hv h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h1, h2, h2.ne', Real.sqrt_pos.2 h2, hv.ne', h1.ne', h2.ne']
  · real_defined [r, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

end OSR.Rubi
