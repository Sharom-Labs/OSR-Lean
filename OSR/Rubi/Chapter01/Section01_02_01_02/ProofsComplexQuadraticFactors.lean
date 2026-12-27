module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Complex powers of a quadratic sharing a linear factor -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace SharedQuadratic

def linear : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
def quadratic : Expr := .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
def complement : Expr := .app2 .add
  (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")))
  (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "x"))

def primary (useQuadratic : Bool) : Expr := if useQuadratic then quadratic else linear

def residual (constant useQuadratic : Bool) (plainLinear : Bool := false) : Expr :=
  let m := if plainLinear then .int 1 else .var "m"
  let z := .pow (primary (useQuadratic && !constant)) (.app2 .add m (.var "p"))
  if constant then z else .app2 .mul z
    (.pow complement (if useQuadratic then .app2 .mul (.int (-1)) m else .var "p"))

def cuts (constant useQuadratic : Bool) : List Expr :=
  if constant then [linear] else [primary useQuadratic, complement]

def reduction (r : CalculusRule) (constant useQuadratic plainLinear : Bool) : CalculusRule := { r with
  result := .app2 .mul (.app2 .div r.body (residual constant useQuadratic plainLinear)) (.var "I1")
  integrals := [("I1", residual constant useQuadratic plainLinear)]
  offCutComplex := cuts constant useQuadratic
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0),
    if constant then .eq (.var "c") (.int 0) else .ne (.var "c") (.int 0)] }

/-- The quadratic derivative only vanishes at the vertex. -/
private theorem quadratic_varies {a b c : ℂ} (hc : c ≠ 0) (t : ℂ) :
    HasNonzeroDerivativeNear t fun z => a + b * z + c * z ^ 2 := by
  have h := eventually_ne_zero_linear b (b := 2 * c) (mul_ne_zero two_ne_zero hc) t
  refine ⟨fun z => b + (2*c)*z, h.mono fun z hz => ⟨?_,hz⟩⟩
  convert (((hasDerivAt_id' z).const_mul b).const_add a).add
    (((hasDerivAt_id' z).pow 2).const_mul c) using 1; ring

theorem reduction_holds (r : CalculusRule) (constant useQuadratic plainLinear : Bool)
    (hx : r.x = "x") (hs : r.shape = .antiderivRec) (he : r.excluded = [])
    (hf : r.body = .app2 .mul (if plainLinear then linear else .pow linear (.var "m")) (.pow quadratic (.var "p"))) :
    (reduction r constant useQuadratic plainLinear).HoldsOffAllCutsWithHeads [] .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨hs,hx,he,rfl,rfl⟩
    (by rw [hf]; cases constant <;> cases useQuadratic <;> cases plainLinear <;> decide)
    (by cases constant <;> simp [reduction, cuts]) (by simp [AllHeadsHaveMeaning]) ?_
  intro E _ env hc t ht
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hTwo : I.toInt? (2 : ℂ) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have hTwoDefined (z : ℂ) : ∃ n : ℤ, I.toInt? (2 : ℂ) = some n ∧ (n < 0 → z ≠ 0) :=
    ⟨2, hTwo, by omega⟩
  have hp2 (z : ℂ) : P.pow z (2 : ℂ) = z ^ 2 := Complex.cpow_natCast z 2
  have readScalar (z : ℂ) :
      exprValue I P (Function.update env "x" z) linear = env "d" + env "e" * z ∧
      exprValue I P (Function.update env "x" z) quadratic = env "a" + env "b" * z + env "c" * z^2 ∧
      exprValue I P (Function.update env "x" z) complement = env "b"*env "e" + -1*env "c"*env "d" + env "c"*env "e"*z := by
    simp only [linear, quadratic, complement]
    read_rule
  have definedScalar (z : ℂ) :
      TermIsDefined I P (Function.update env "x" z) linear ∧
      TermIsDefined I P (Function.update env "x" z) quadratic ∧
      TermIsDefined I P (Function.update env "x" z) complement := by
    simp only [linear, quadratic, complement]
    read_rule
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let m : ℂ := if plainLinear then 1 else env "m"
  let p := env "p"
  let u (z : ℂ) := d + e*z
  let q (z : ℂ) := a + b*z + c*z^2
  let v (z : ℂ) := b*e + -1*c*d + c*e*z
  have he0 : e ≠ 0 := by
    have h := hc
    cases constant <;> simp only [reduction, ite_false, ite_true] at h <;> read_rule at h <;> exact h.2.1
  have hFactor : c*d^2 + -1*b*d*e + a*e^2 = 0 := by
    have h := hc
    cases constant <;> simp only [reduction, ite_false, ite_true] at h <;> read_rule at h <;> exact h.1
  have hc0 : if constant then c = 0 else c ≠ 0 := by
    cases constant <;> simp only [reduction, ite_false, ite_true] at hc ⊢ <;> read_rule at hc <;> exact hc.2.2
  have hq (z : ℂ) : q z * e ^ 2 = u z * v z := by dsimp [u,q,v]; linear_combination hFactor
  have readBody (z : ℂ) : TermIsDefined I P (Function.update env "x" z) r.body ↔
      P.powDefined (u z) m ∧ P.powDefined (q z) p := by
    rw [hf]
    cases plainLinear
    · simp only [Bool.false_eq_true, ite_false, linear, quadratic, u, q, a, b, c, d, e, m, p]
      read_rule
    · simp only [ite_true, linear, quadratic, u, q, a, b, c, d, e, m, p]
      read_rule
      refine ⟨fun DQ => ⟨?_, DQ⟩, And.right⟩
      refine Or.inr ⟨?_, 1, by norm_num⟩
      intro h
      change u z = 0 at h
      exact (mul_ne_zero (L.pow.ne_zero _ _ DQ) (pow_ne_zero 2 he0)) (by rw [hq z, h, zero_mul])
  have hl : HasNonzeroDerivativeNear t u := ((HasNonzeroDerivativeNear.var t).const_mul he0).const_add d
  have hr (h : c ≠ 0) : HasNonzeroDerivativeNear t v :=
    ((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero h he0)).const_add (b*e + -1*c*d)
  have hLin : HasNonzeroDerivativeNear t fun z => exprValue I P (Function.update env "x" z) linear :=
    hl.congr fun z => (readScalar z).1
  have hQuad (h : c ≠ 0) : HasNonzeroDerivativeNear t fun z => exprValue I P (Function.update env "x" z) quadratic :=
    (quadratic_varies h t).congr fun z => (readScalar z).2.1
  have hComp (h : c ≠ 0) : HasNonzeroDerivativeNear t fun z => exprValue I P (Function.update env "x" z) complement :=
    (hr h).congr fun z => (readScalar z).2.2
  refine ⟨?_, ?_⟩
  · intro s hs
    cases constant <;> cases useQuadratic <;> simp only [reduction, cuts, primary, ite_true, ite_false,
      Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hs
    · rcases hs with rfl | rfl
      · exact ⟨.of_forall fun z => (definedScalar z).1, hLin⟩
      · exact ⟨.of_forall fun z => (definedScalar z).2.2, hComp hc0⟩
    · rcases hs with rfl | rfl
      · exact ⟨.of_forall fun z => (definedScalar z).2.1, hQuad hc0⟩
      · exact ⟨.of_forall fun z => (definedScalar z).2.2, hComp hc0⟩
    · subst s
      exact ⟨.of_forall fun z => (definedScalar z).1, hLin⟩
    · subst s
      exact ⟨.of_forall fun z => (definedScalar z).1, hLin⟩
  · intro hcut
    obtain ⟨Du,Dq⟩ := (readBody t).1 ht.self_of_nhds
    have hu0 := L.pow.ne_zero _ _ Du
    have hq0 := L.pow.ne_zero _ _ Dq
    have hv0 : v t ≠ 0 := fun h => (mul_ne_zero hq0 (pow_ne_zero 2 he0)) (by rw [hq t, h, mul_zero])
    let lu := e * (u t)⁻¹
    let lv := c*e * (v t)⁻¹
    have su : HasLogarithmicDerivativeAt u lu t := .of_deriv
      (by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul e).const_add d) hu0
    have sv : HasLogarithmicDerivativeAt v lv t := .of_deriv
      (by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (c*e)).const_add (b*e + -1*c*d)) hv0
    have sq : HasLogarithmicDerivativeAt q (lu + lv) t := by
      refine (((su.mul sv).mul (.const (inv_ne_zero (pow_ne_zero 2 he0)) t)).congr
        (.of_forall fun z => ?_)).congr_logarithmic_derivative (add_zero _)
      rw [← hq z, mul_inv_cancel_right₀ (pow_ne_zero 2 he0)]
    have sNum := (su.pow L Du).mul (sq.pow L Dq)
    let H (z : ℂ) : ℂ :=
      if constant then P.pow (u z) (m+p)
      else if useQuadratic then P.pow (q z) (m+p) * P.pow (v z) (-m)
      else P.pow (u z) (m+p) * P.pow (v z) p
    have sDen : HasLogarithmicDerivativeAt H (m*lu + p*(lu+lv)) t := by
      cases constant <;> cases useQuadratic
      · have D₁ : P.powDefined (u t) (m+p) := Or.inl (hcut linear (by simp [reduction, cuts, primary]))
        have D₂ : P.powDefined (v t) p := Or.inl (by
          dsimp [v,b,c,d,e]
          rw [← (readScalar t).2.2]
          exact hcut complement (by simp [reduction, cuts]))
        exact ((su.pow L D₁).mul (sv.pow L D₂)).congr_logarithmic_derivative (by ring)
      · have D₁ : P.powDefined (q t) (m+p) := Or.inl (hcut quadratic (by simp [reduction, cuts, primary]))
        have D₂ : P.powDefined (v t) (-m) := Or.inl (by
          dsimp [v,b,c,d,e]
          rw [← (readScalar t).2.2]
          exact hcut complement (by simp [reduction, cuts]))
        exact ((sq.pow L D₁).mul (sv.pow L D₂)).congr_logarithmic_derivative (by ring)
      all_goals
        have D₁ : P.powDefined (u t) (m+p) := Or.inl (hcut linear (by simp [reduction, cuts]))
        have hLv : lv = 0 := by dsimp [lv]; rw [show c = 0 from hc0]; ring
        exact (su.pow L D₁).congr_logarithmic_derivative (by rw [hLv]; ring)
    have hSum : HasDerivAt (fun z => (P.pow (u z) m * P.pow (q z) p) * (H z)⁻¹) 0 t :=
      (sNum.mul sDen.inv).hasDerivAt_zero (by ring)
    have evalH (z : ℂ) : exprValue I P (Function.update env "x" z) (residual constant useQuadratic plainLinear) = H z := by
      cases constant <;> cases useQuadratic <;> cases plainLinear <;> simp only [residual, primary, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, H] <;> read_rule <;>
        simp only [(readScalar z).1, (readScalar z).2.1, (readScalar z).2.2, Int.cast_one, neg_one_mul, u, q, v, a, b, c, d, e, m, p, ite_true, ite_false, Bool.false_eq_true]
    have df : TermIsDefined I P (Function.update env "x" t) (residual constant useQuadratic plainLinear) := by
      cases constant <;> cases useQuadratic <;> cases plainLinear <;> simp only [residual, primary, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false] <;> read_rule <;>
        simp only [(definedScalar t).1, (definedScalar t).2.1, (definedScalar t).2.2, and_true, true_and,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, false_and, false_or, or_true]
      case false.false.false | false.false.true =>
        exact ⟨Or.inl (hcut linear (by simp [reduction,cuts,primary])),
          Or.inl (hcut complement (by simp [reduction,cuts]))⟩
      case false.true.false =>
        exact ⟨Or.inl (hcut quadratic (by simp [reduction,cuts,primary])),
          Or.inl (hcut complement (by simp [reduction,cuts]))⟩
      case false.true.true =>
        exact ⟨Or.inl (hcut quadratic (by simp [reduction,cuts,primary])),
          Or.inl ⟨-1, by norm_num, fun _ hz => hv0 (by simpa only [(readScalar t).2.2] using hz)⟩⟩
      all_goals exact Or.inl (hcut linear (by simp [reduction,cuts]))
    have ev (z : ℂ) := L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" z)
    have evalF (z : ℂ) : exprValue I P (Function.update env "x" z) r.body = P.pow (u z) m * P.pow (q z) p := by
      rw [hf]
      cases plainLinear
      · simp only [Bool.false_eq_true, ite_false]
        change P.pow (exprValue I P (Function.update env "x" z) linear) ((Function.update env "x" z) "m") *
          P.pow (exprValue I P (Function.update env "x" z) quadratic) ((Function.update env "x" z) "p") = _
        rw [(readScalar z).1, (readScalar z).2.1, Function.update_of_ne (by decide : "m" ≠ "x"),
          Function.update_of_ne (by decide : "p" ≠ "x")]
        rfl
      · simp only [ite_true]
        change exprValue I P (Function.update env "x" z) linear *
          P.pow (exprValue I P (Function.update env "x" z) quadratic) ((Function.update env "x" z) "p") = _
        rw [(readScalar z).1, (readScalar z).2.1, Function.update_of_ne (by decide : "p" ≠ "x")]
        change u z * P.pow (q z) p = (u z) ^ (1 : ℂ) * P.pow (q z) p
        rw [Complex.cpow_one]
    have evalC (z : ℂ) : exprValue I P (Function.update env "x" z) (.app2 .div r.body (residual constant useQuadratic plainLinear)) =
        P.pow (u z) m * P.pow (q z) p * (H z)⁻¹ := by
      rw [← (ev z _).1]
      change evalWithPowers I P (Function.update env "x" z) r.body /
        evalWithPowers I P (Function.update env "x" z) (residual constant useQuadratic plainLinear) = _
      rw [(ev z r.body).1, (ev z (residual constant useQuadratic plainLinear)).1, evalF, evalH, div_eq_mul_inv]
    refine ⟨df, ?_, hSum.congr_of_eventuallyEq (.of_forall evalC), ?_⟩
    · change TermIsDefined I P (Function.update env "x" t) (.app2 .div r.body (residual constant useQuadratic plainLinear))
      rw [← (ev t _).2]
      change DefinedWithPowers I P (Function.update env "x" t) r.body ∧
        DefinedWithPowers I P (Function.update env "x" t) (residual constant useQuadratic plainLinear) ∧
          evalWithPowers I P (Function.update env "x" t) (residual constant useQuadratic plainLinear) ≠ 0
      exact ⟨(ev t r.body).2.2 ht.self_of_nhds, (ev t _).2.2 df, by rw [(ev t _).1, evalH]; exact sDen.1⟩
    · change exprValue I P _ (.app2 .div r.body (residual constant useQuadratic plainLinear)) *
        exprValue I P _ (residual constant useQuadratic plainLinear) = exprValue I P _ r.body
      rw [evalC, evalH, evalF, mul_assoc, inv_mul_cancel₀ sDen.1, mul_one]

end SharedQuadratic

private noncomputable def varyingFactorsSample (k : String) : ℂ :=
  if k = "a" then -2 else if k = "b" then -1 else if k = "m" || k = "p" then 1 / 2 else
  if k = "x" then 3 else 1

private noncomputable def constantComplementSample (k : String) : ℂ :=
  if k = "c" then 0 else if k = "m" || k = "p" then 1 / 2 else 1

/-- Combine the exponents locally, retaining the principal-branch phase in the quotient. -/
def rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut : CalculusRule := { rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:24"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual false false)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual false false)]
  offCutComplex := SharedQuadratic.cuts false false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting false false false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex varyingFactorsSample c) ∧
    DefinedWithPowers .complex .complex varyingFactorsSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.body rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.offCutComplex) := by
  norm_num [varyingFactorsSample, rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut, rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Absorb the constant complementary factor without taking its power separately. -/
def rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement : CalculusRule := { rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:24"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual true false)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual true false)]
  offCutComplex := SharedQuadratic.cuts true false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .eq (.var "c") (.int 0)] }

def rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting true false false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement.conditions,
    ConditionHoldsWithPowers .complex .complex constantComplementSample c) ∧
    DefinedWithPowers .complex .complex constantComplementSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement.body rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement.offCutComplex) := by
  norm_num [constantComplementSample, rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewritingConstantComplement, rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Combine the exponents locally, retaining the principal-branch phase in the quotient. -/
def rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut : CalculusRule := { rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:31"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual false true)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual false true)]
  offCutComplex := SharedQuadratic.cuts false true
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting false true false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex varyingFactorsSample c) ∧
    DefinedWithPowers .complex .complex varyingFactorsSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.body rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.offCutComplex) := by
  norm_num [varyingFactorsSample, rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut, rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Absorb the constant complementary factor without taking its power separately. -/
def rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement : CalculusRule := { rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:31"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual true false)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual true false)]
  offCutComplex := SharedQuadratic.cuts true false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .eq (.var "c") (.int 0)] }

def rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting true false false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement.conditions,
    ConditionHoldsWithPowers .complex .complex constantComplementSample c) ∧
    DefinedWithPowers .complex .complex constantComplementSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement.body rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement.offCutComplex) := by
  norm_num [constantComplementSample, rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewritingConstantComplement, rubi01_02_01_02Rule031LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Combine the exponents locally, retaining the principal-branch phase in the quotient. -/
def rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut : CalculusRule := { rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:27"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual false true)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual false true)]
  offCutComplex := SharedQuadratic.cuts false true
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting false true false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex varyingFactorsSample c) ∧
    DefinedWithPowers .complex .complex varyingFactorsSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.body rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.offCutComplex) := by
  norm_num [varyingFactorsSample, rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut, rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Absorb the constant complementary factor without taking its power separately. -/
def rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement : CalculusRule := { rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:27"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual true false)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual true false)]
  offCutComplex := SharedQuadratic.cuts true false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .eq (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting true false false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement.conditions,
    ConditionHoldsWithPowers .complex .complex constantComplementSample c) ∧
    DefinedWithPowers .complex .complex constantComplementSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement.body rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement.offCutComplex) := by
  norm_num [constantComplementSample, rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewritingConstantComplement, rubi01_02_01_02Version4_16Rule027LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

end OSR.Rubi
