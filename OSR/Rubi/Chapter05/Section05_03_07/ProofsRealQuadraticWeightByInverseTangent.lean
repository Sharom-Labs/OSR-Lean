module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules027To028
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: a function of an inverse tangent and a power of a quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder : CalculusRule := { rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution with
  id := "integration.rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:74"
  offCutComplex := []
  conditions := [.ne (.var "v2") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "v0")) (.var "v2"))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "v0")) (.var "v2"))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2)))) (.int 0)] }

def rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder.heads : List HeadSemantics := []

theorem rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder.heads rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L : InterpretationLaws I P := .realWithHeads E
  let C : CosineOfArctanLaws I := .realWithHeads E
  let A : TrigAndExpLaws I := .realWithHeads E
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.arctan (env "a" + env "b" * x), fun v => ?_, fun x hF => ?_⟩
  · simp [exprValue, rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder, rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution]
  replace hF := hF.self_of_nhds
  simp only [rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitutionWithoutIntegerOrder, rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨hv, e2, e3⟩ := hc
  have hb : env "b" ≠ 0 := by
    intro hb
    rw [hb] at e3
    rcases mul_eq_zero.mp (by simpa using e3 : 4 * env "v2" ^ 2 = 0) with h | h
    · norm_num at h
    · exact (pow_ne_zero 2 hv) h
  let Δ := env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")
  have he2 : Δ * (env "a" * env "b") = -(2 * env "v1" * env "v2") := by
    dsimp [Δ]
    linear_combination e2 / 2
  have hd : Δ ≠ 0 := by
    intro hz
    have hz' : env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2") = 0 := hz
    have h : (4 : ℝ) * env "v2" ^ 2 = 0 := by
      linear_combination e3 - env "b" ^ 2 * hz'
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hv)) h
  have e1 : Δ * env "a" ^ 2 + env "v1" ^ 2 = 0 := by
    apply (mul_right_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 hb)))
    rw [zero_mul]
    have h := congrArg (fun z : ℝ => z ^ 2) he2
    have h3 : Δ * env "b" ^ 2 = -(4 * env "v2" ^ 2) := by
      dsimp [Δ]
      linear_combination e3
    linear_combination h + env "v1" ^ 2 * h3
  have hl : I.arctanDefined (env "a" + env "b" * x) := by tauto
  obtain ⟨s1, s2⟩ := C.sec_arctan_sq A hl
  have h4 : (4 : ℝ) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination (by exact e1 : (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * env "a" ^ 2 + env "v1" ^ 2 = 0) + x * e2 + x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := hF.2
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  let q := 1 + (env "a" + env "b" * x) ^ 2
  let c := -1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹
  let secθ := I.fn .sec (I.arctan (env "a" + env "b" * x))
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 < secθ := by
    dsimp [secθ]
    rw [A.sec_eq]
    exact inv_pos.2 (Real.cos_arctan_pos _)
  have p2 : P.powDefined secθ (2 * (env "n" + 1)) := .inl hs
  have hp' : P.powDefined (q * c) (env "n") := by rw [mul_comm]; exact key ▸ hp
  have p1 : P.powDefined c (env "n") := by
    have h := pow_defined_scale_real (E := E) q⁻¹ (q * c) (env "n") (inv_pos.2 hq) hp'
    rwa [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at h
  have eqP := (L.alg.mul_base q c (env "n") (.inr hq) hp' p1).2
  have eS : secθ ^ 2 = q := s2
  have p3 : P.pow secθ (2 * (env "n" + 1)) = P.pow q (env "n") * q := by
    change secθ ^ (2 * (env "n" + 1)) = q ^ env "n" * q
    rw [Real.rpow_mul hs.le, Real.rpow_two, eS, Real.rpow_add hq, Real.rpow_one]
  refine ⟨(1 + (env "a" + env "b" * x) ^ 2)⁻¹ * env "b", by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    exact (C.hasStrictDerivAt_arctan hl).comp x (hasStrictDerivAt_affine _ _ x)
  · exact mul_ne_zero (inv_ne_zero w0) hb
  · tauto
  · rw [p3, key, show c * q = q * c by ring, eqP]
    rw [← show q = 1 + (env "a" + env "b" * x) ^ 2 from rfl]
    rw [← show c = -1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹ from rfl]
    field_simp [hq.ne', hb]
  · exact ⟨⟨h4, p1⟩, hb⟩

end OSR.Rubi
