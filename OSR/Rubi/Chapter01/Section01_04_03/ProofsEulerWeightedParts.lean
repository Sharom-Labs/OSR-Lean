module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsAtRepeatedEulerRoots
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionByFoldParts
public import OSR.Toolkit.ClippedAffineBranches
import OSR.Toolkit.EulerWeightedParts
import OSR.Toolkit.PiecewiseLinear

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted
abbrev ew (s : String) := Expr.var s
abbrev ewX := foldS (ew "x") foldCenter
abbrev ewOrder := foldA (foldM (.int 2) (ew "m")) (.int 1)
abbrev ewWeightBase := foldA (foldA (ew "g") (foldM (ew "h") (ew "x")))
  (foldM (ew "i") (.pow (ew "x") (.int 2)))
abbrev ewWeight : Expr := .pow ewWeightBase (ew "m")
abbrev ewSquare := foldA (foldA (ew "a") (foldM (ew "b") (ew "x")))
  (foldM (ew "c") (.pow (ew "x") (.int 2)))
abbrev ewCoeff (resonant : Bool) : Expr :=
  if resonant then foldD (.app1 .ln ewSquare) (.int 2) else foldD (.int 1) ewOrder
abbrev ewResidual (resonant : Bool) : Expr :=
  foldM (foldM (foldM ewWeight (ewCoeff resonant))
    (foldM (ew "n") (.pow eulerFoldY (foldS (ew "n") (.int 1)))))
    (foldS eulerFoldY (foldOffset foldCenter))

/-- Integration by parts avoids dividing by the slope of the Euler substitution. -/
def eulerWeightedParts (resonant : Bool) (source : CalculusRule := written) : CalculusRule :=
  { source with
    id := if resonant then "integration.rubi01_04_03Rule021EulerWeightedLogParts"
      else "integration.rubi01_04_03Rule021EulerWeightedPowerParts"
    shape := .antiderivRec
    substs := []
    conditions := source.conditions ++ [.eq foldDisc (.int 0), .ne (ew "c") (.int 0),
      if resonant then .eq ewOrder (.int 0) else .ne ewOrder (.int 0)]
    result := foldS (foldM (foldM ewX (ewCoeff resonant)) source.body) (ew "I1")
    integrals := [("I1", ewResidual resonant)] }

private theorem euler_weighted_parts_real (resonant : Bool) :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      (eulerWeightedParts resonant).conditions (eulerWeightedParts resonant).body
      (eulerWeightedParts resonant).result (eulerWeightedParts resonant).integrals := by
  let L := InterpretationLaws.real
  let P := PowerExtension.real
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let g := env "g"; let h := env "h"; let i := env "i"
  let m := env "m"; let n := env "n"
  let z := -b/(2*c)
  let u := d+e*z
  let Q (x : ℝ) := a+b*x+c*x^2
  let W (x : ℝ) := g+h*x+i*x^2
  let Y (x : ℝ) := d+e*x+f*Real.sqrt (Q x)
  let M (x : ℝ) := P.pow (W x) m
  have htest : (e^2 + -1*c*f^2 = 0 ∧ c*g + -1*a*i = 0 ∧ c*h + -1*b*i = 0) ∧
      b^2 - 4*a*c = 0 ∧ c ≠ 0 ∧ (if resonant then 2*m+1 = 0 else 2*m+1 ≠ 0) := by
    cases resonant <;>
      simp [eulerWeightedParts, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
        FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, a,b,c,d,e,f,g,h,i,m] at hc ⊢ <;> tauto
  obtain ⟨⟨hbal, hg, hh⟩, hD, hc0, horder⟩ := htest
  have hW (x : ℝ) : W x = i*(x-z)^2 :=
    euler_weight_eq_centered_square hc0 hD (by linear_combination hg) (by linear_combination hh)
  have hQ (x : ℝ) : Q x = c*(x-z)^2 :=
    euler_weight_eq_centered_square hc0 hD (mul_comm _ _) (mul_comm _ _)
  have hsource : ∀ᶠ x in 𝓝 t, P.powDefined (W x) m ∧ 0 ≤ Q x ∧ P.powDefined (Y x) n := by
    filter_upwards [hF] with x hx
    simpa [eulerWeightedParts, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      TermIsDefined, exprValue, Function.update, FieldInterpretation.real, PowerExtension.real,
      intValue?_eq_some_iff, Real.rpow_natCast, P, W, Y, Q, a,b,c,d,e,f,g,h,i,m,n] using hx
  have hz (x : ℝ) (hx : P.powDefined (W x) m) : x-z ≠ 0 := by
    intro hzero
    exact L.pow.ne_zero _ _ hx (by rw [hW,hzero]; simp)
  have ht := hsource.self_of_nhds
  have hcPos : 0 < c := by
    have hn := ht.2.1
    rw [hQ] at hn
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hn (sq_pos_of_ne_zero (hz t ht.1))) (Ne.symm hc0)
  have hqPos (x : ℝ) (hx : P.powDefined (W x) m) : 0 < Q x := by
    rw [hQ]
    exact mul_pos hcPos (sq_pos_of_ne_zero (hz x hx))
  have dY : HasDerivAt Y ((Y t-u)/(t-z)) t := hasDerivAt_euler_repeated_real hcPos hD (hz t ht.1)
  have dM : HasDerivAt M (2*m*M t/(t-z)) t := by
    have hv := ht.1
    rw [hW] at hv
    have dd := hasDerivAt_centered_square_power L.pow hv
    rw [← hW] at dd
    exact dd.congr_of_eventuallyEq (.of_forall fun x => congrArg (fun w => P.pow w m) (hW x))
  let C (x : ℝ) := if resonant then Real.log (Q x)/2 else (2*m+1)⁻¹
  have dA : HasDerivAt (fun x => (x-z)*C x*M x) (M t) t := by
    cases resonant
    · have dd := hasDerivAt_centered_weight_primitive (hz t ht.1) dM horder
      exact dd.congr_of_eventuallyEq (.of_forall fun x => by simp [C]; ring)
    · have dQ : HasDerivAt Q (2*c*(t-z)) t := by
        apply (((((hasDerivAt_id' t).sub_const z).fun_pow 2).const_mul c).congr_of_eventuallyEq (.of_forall hQ)).congr_deriv
        simp; ring
      have dl : HasDerivAt (fun x => Real.log (Q x)) (2/(t-z)) t := by
        apply ((Real.hasDerivAt_log (hqPos t ht.1).ne').comp t dQ).congr_deriv
        rw [hQ]
        field_simp [hc0, hz t ht.1]
      have dd := hasDerivAt_centered_weight_log_primitive (hz t ht.1) dM horder dl
      exact dd.congr_of_eventuallyEq (.of_forall fun x => by simp [C]; ring)
  have dPow := L.pow.hasDerivAt_comp_div (f := Y) ht.2.2 dY
  refine ⟨fun x => (x-z)*C x*M x*P.pow (Y x) n, _, -1, dA.fun_mul dPow, ?_, ?_⟩
  · have hy0 := L.pow.ne_zero _ _ ht.2.2
    have hs := L.pow.pow_sub_one n hy0
    have hv : exprValue FieldInterpretation.real P (Function.update env "x" t) (written).body = M t*P.pow (Y t) n := by
      simp [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
        exprValue, Function.update, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast,
        M,P,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n]
    change exprValue FieldInterpretation.real P (Function.update env "x" t) (written).body = _
    rw [hv]
    have hr : exprValue FieldInterpretation.real P (Function.update env "x" t) (ewResidual resonant) =
        M t*C t*(n*P.pow (Y t) (n-1))*(Y t-u) := by
      cases resonant <;> simp [ewCoeff, evalWithPowers, exprValue, Function.update, FieldInterpretation.real, P,
        PowerExtension.real, Real.rpow_natCast, M,C,W,Y,Q,u,z,a,b,c,d,e,f,g,h,i,m,n]
    rw [hr, hs]
    field_simp [hz t ht.1, hy0]
    ring
  · filter_upwards [hF, hsource] with x hbody hx
    have hy' := L.pow.defined_sub_one hx.2.2
    have hq := hqPos x hx.1
    have h2c : 2*c ≠ 0 := mul_ne_zero two_ne_zero hc0
    simp [eulerWeightedParts, ewCoeff, TermIsDefined, exprValue, Expr.closed, Function.update,
      assignmentWithIntegralValues, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast,
      intValue?_eq_some_iff, P, W, Y, Q, a,b,c,d,e,f,g,h,i,m,n] at hx hy' hq h2c horder ⊢
    cases resonant <;> simp at horder
    all_goals simp [ewCoeff, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, DefinedWithPowers, evalWithPowers, TermIsDefined, exprValue, Expr.closed, Function.update,
      assignmentWithIntegralValues, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast,
      intValue?_eq_some_iff, P, C, M, W, Y, Q, u,z,a,b,c,d,e,f,g,h,i,m,n, h2c, hq, hq.le, hx.1, hx.2.2, hy']
    · refine ⟨horder, fun Φ => ⟨horder, ?_⟩⟩
      ring
    · have hd : (∃ n : ℤ, (2 : ℝ) = n ∧ (n < 0 → x ≠ 0)) :=
        ⟨2, by norm_num, by omega⟩
      refine ⟨Or.inl hd, fun Φ => ⟨Or.inl hd, ?_⟩⟩
      ring

/-- The nonresonant chart includes both local slopes of the Euler coordinate. -/
def rubi01_04_03Rule021EulerWeightedPowerParts : CalculusRule :=
  eulerWeightedParts false rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted

/-- At the resonant order the boundary term uses the logarithm of the original radicand. -/
def rubi01_04_03Rule021EulerWeightedLogParts : CalculusRule :=
  eulerWeightedParts true rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted

theorem rubi01_04_03Rule021EulerWeightedPowerParts_holds_real :
    rubi01_04_03Rule021EulerWeightedPowerParts.HoldsForAllExponents .real :=
  euler_weighted_parts_real false

theorem rubi01_04_03Rule021EulerWeightedLogParts_holds_real :
    rubi01_04_03Rule021EulerWeightedLogParts.HoldsForAllExponents .real :=
  euler_weighted_parts_real true

end OSR.Rubi
