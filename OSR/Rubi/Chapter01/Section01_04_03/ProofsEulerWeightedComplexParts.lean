module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedParts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EulerWeightedParts
import OSR.Toolkit.EulerComplexParts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted
private abbrev WeightedEulerDefined (E : HeadInterpretation ℂ) :=
  HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) .complex ["x", "I1"]

set_option maxHeartbeats 600000 in
private theorem euler_weighted_parts_complex (E : HeadInterpretation ℂ) (resonant : Bool) :
    (eulerWeightedParts resonant).HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (WeightedEulerDefined E)
      (ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex) (eulerWeightedParts resonant).body := by
  simp only [CalculusRule.HoldsOnDomain, eulerWeightedParts]
  intro env hc t hF
  have hxvar : (written).x = "x" := rfl
  simp only [hxvar] at hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let g := env "g"; let h := env "h"; let i := env "i"
  let m := env "m"; let n := env "n"
  let z := -b/(2*c)
  let u := d+e*z
  let Q (x : ℂ) := a+b*x+c*x^2
  let W (x : ℂ) := g+h*x+i*x^2
  let Y (x : ℂ) := d+e*x+f*ComplexFunctions.sqrt (Q x)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  let M (x : ℂ) := P.pow (W x) m
  have htest : (e^2 + -1*c*f^2 = 0 ∧ c*g + -1*a*i = 0 ∧ c*h + -1*b*i = 0) ∧
      b^2 - 4*a*c = 0 ∧ c ≠ 0 ∧ (if resonant then 2*m+1 = 0 else 2*m+1 ≠ 0) := by
    have he := (hc _ (List.mem_append_left _ (List.mem_cons_self ..))).2.2
    have hg := (hc _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.2
    have hh := (hc _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))).2.2
    have hd := (hc _ (List.mem_append_right _ (List.mem_cons_self ..))).2.2
    have h0 := (hc _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.2
    have ho (v : Condition) (hv : v = (if resonant then .eq ewOrder (.int 0) else .ne ewOrder (.int 0))) :=
      hc v (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr hv))))
    cases resonant <;>
      first | have ho := (ho (.ne ewOrder (.int 0)) rfl).2.2 | have ho := (ho (.eq ewOrder (.int 0)) rfl).2.2
    all_goals simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_natCast, a,b,c,e,f,g,h,i,m] using
      And.intro (And.intro he (And.intro hg hh)) (And.intro hd (And.intro h0 ho))
  obtain ⟨⟨hbal, hg, hh⟩, hD, hc0, horder⟩ := htest
  have hW (x : ℂ) : W x = i*(x-z)^2 :=
    euler_weight_eq_centered_square hc0 hD (by linear_combination hg) (by linear_combination hh)
  have hQ (x : ℂ) : Q x = c*(x-z)^2 :=
    euler_weight_eq_centered_square hc0 hD (mul_comm _ _) (mul_comm _ _)
  have hsource : ∀ᶠ x in 𝓝 t, P.powDefined (W x) m ∧ (Q x ∈ Complex.slitPlane ∨ Q x = 0) ∧ P.powDefined (Y x) n := by
    filter_upwards [hF] with x hx
    simp [eulerWeightedParts, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      WeightedEulerDefined, HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_natCast,
      P,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n] at hx ⊢
    exact ⟨hx.1.2, hx.2.1.2, hx.2.2⟩
  have hz (x : ℂ) (hx : P.powDefined (W x) m) : x-z ≠ 0 := by
    intro hzero
    exact K.ne_zero _ _ hx (by rw [hW,hzero]; simp)
  have ht := hsource.self_of_nhds
  have hcut (x : ℂ) (hw : P.powDefined (W x) m) (hq : Q x ∈ Complex.slitPlane ∨ Q x = 0) : Q x ∈ Complex.slitPlane :=
    hq.resolve_right fun heq => mul_ne_zero hc0 (pow_ne_zero 2 (hz x hw)) ((hQ x).symm ▸ heq)
  have dY : HasDerivAt Y ((Y t-u)/(t-z)) t := by
    obtain ⟨s, hs, hv, -⟩ := hasDerivAt_euler_repeated_complex (d := d) (e := e) (f := f) hc0 hD (by linear_combination hbal) (hcut t ht.1 ht.2.1)
    exact hs.congr_deriv ((eq_div_iff (hz t ht.1)).2 hv.symm)
  have dM : HasDerivAt M (2*m*M t/(t-z)) t := by
    have hv := ht.1
    rw [hW] at hv
    have dd := hasDerivAt_centered_square_power K hv
    rw [← hW] at dd
    exact dd.congr_of_eventuallyEq (.of_forall fun x => congrArg (fun w => P.pow w m) (hW x))
  let C (x : ℂ) := if resonant then Complex.log (Q x)/2 else (2*m+1)⁻¹
  have dA : HasDerivAt (fun x => (x-z)*C x*M x) (M t) t := by
    cases resonant
    · have dd := hasDerivAt_centered_weight_primitive (hz t ht.1) dM horder
      exact dd.congr_of_eventuallyEq (.of_forall fun x => by simp [C]; ring)
    · have dQ : HasDerivAt Q (2*c*(t-z)) t := by
        apply (((((hasDerivAt_id' t).sub_const z).fun_pow 2).const_mul c).congr_of_eventuallyEq (.of_forall hQ)).congr_deriv
        simp; ring
      have dl : HasDerivAt (fun x => Complex.log (Q x)) (2/(t-z)) t := by
        apply ((Complex.hasDerivAt_log (hcut t ht.1 ht.2.1)).comp t dQ).congr_deriv
        rw [hQ]
        field_simp [hc0, hz t ht.1]
      have dd := hasDerivAt_centered_weight_log_primitive (hz t ht.1) dM horder dl
      exact dd.congr_of_eventuallyEq (.of_forall fun x => by simp [C]; ring)
  have hRval (x : ℂ) : evalWithPowers I P (Function.update env "x" x) (ewResidual resonant) =
      M x*C x*(n*P.pow (Y x) (n-1))*(Y x-u) := by
    cases resonant <;> simp [ewCoeff, evalWithPowers, Function.update, I, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, P, PowerExtension.complexWithHeads, Complex.cpow_natCast,
      M,C,W,Y,Q,u,z,a,b,c,d,e,f,g,h,i,m,n]
  have hp2 (x : ℂ) : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → x ≠ 0) := ⟨2, by norm_num, by omega⟩
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    filter_upwards [hsource] with x hx
    have hy := K.defined_sub_one hx.2.2
    have hq := hcut x hx.1 hx.2.1
    have h2c : 2*c ≠ 0 := mul_ne_zero two_ne_zero hc0
    cases resonant <;> simp at horder
    all_goals simp [ewCoeff, WeightedEulerDefined, HasValueOffCuts, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
      Complex.cpow_natCast, P,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n] at hx hy hq h2c horder ⊢
    · exact ⟨⟨⟨hx.1, horder⟩, hx.2.1, hy⟩, hx.2.1, h2c⟩
    · exact ⟨⟨⟨hx.1, .inl (hp2 x), Complex.slitPlane_ne_zero hq⟩, hx.2.1, hy⟩, hx.2.1, h2c⟩
  · intro Φ hΦ
    have hJ := hΦ ("I1", ewResidual resonant) (List.mem_singleton_self _)
    change HasDerivAt (Φ "I1") (evalWithPowers I P (Function.update env "x" t) (ewResidual resonant)) t at hJ
    rw [hRval] at hJ
    have dJ : HasDerivAt (Φ "I1") (((t-z)*C t*M t)*(n*P.pow (Y t) (n-1))*((Y t-u)/(t-z))) t := by
      apply hJ.congr_deriv
      field_simp [hz t ht.1]
    have hD := hasDerivAt_euler_weighted_parts K dA ht.2.2 dY dJ
    refine ⟨?_, ?_⟩
    · filter_upwards [hsource] with x hx
      have hq := hcut x hx.1 hx.2.1
      have h2c : 2*c ≠ 0 := mul_ne_zero two_ne_zero hc0
      cases resonant <;> simp at horder
      all_goals simp [ewCoeff, WeightedEulerDefined, HasValueOffCuts, PrincipalDomain.complex,
        Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update, assignmentWithIntegralValues,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        intValue?_eq_some_iff, Complex.cpow_natCast,
        rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
        P,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n] at hx hq h2c horder ⊢
      · exact ⟨⟨h2c, horder⟩, ⟨.inl (hp2 x), hx.1⟩, ⟨.inl (hp2 x), hx.2.1⟩, hx.2.2⟩
      · exact ⟨⟨h2c, .inl (hp2 x), Complex.slitPlane_ne_zero hq⟩,
          ⟨.inl (hp2 x), hx.1⟩, ⟨.inl (hp2 x), hx.2.1⟩, hx.2.2⟩
    · have hv : M t * P.pow (Y t) n = evalWithPowers I P (Function.update env "x" t) (written).body := by
        simp [I, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          PowerExtension.complexWithHeads, Complex.cpow_natCast,
          rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
          rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
          M,P,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n]
      apply (hD.congr_deriv hv).congr_of_eventuallyEq
      refine .of_forall fun x => ?_
      cases resonant <;> simp [ewCoeff, I, evalWithPowers, Function.update, assignmentWithIntegralValues,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
          Complex.cpow_natCast, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
          rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
          C,M,P,W,Y,Q,z,a,b,c,d,e,f,g,h,i,m,n] <;> ring

def rubi01_04_03Rule021EulerWeightedPowerParts.heads : List HeadSemantics := []
def rubi01_04_03Rule021EulerWeightedLogParts.heads : List HeadSemantics := []

theorem rubi01_04_03Rule021EulerWeightedPowerParts_holds_complex :
    rubi01_04_03Rule021EulerWeightedPowerParts.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule021EulerWeightedPowerParts.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule021EulerWeightedPowerParts.heads],
    fun E _ => ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim,
      euler_weighted_parts_complex E false⟩⟩

theorem rubi01_04_03Rule021EulerWeightedLogParts_holds_complex :
    rubi01_04_03Rule021EulerWeightedLogParts.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule021EulerWeightedLogParts.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule021EulerWeightedLogParts.heads],
    fun E _ => ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim,
      euler_weighted_parts_complex E true⟩⟩

end OSR.Rubi
