module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EulerWeightedParts

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted

abbrev ewaQ := foldA (ew "a") (foldM (ew "b") (ew "x"))
abbrev ewaS := foldRoot ewaQ
abbrev ewaB := foldA (ew "g") (foldM (ew "h") (foldD (foldS (.pow (ew "x") (.int 2)) (ew "a")) (ew "b")))
abbrev ewaY := foldA (ew "d") (foldM (ew "f") (ew "x"))
abbrev ewaResidual := foldM (foldM (ew "x") (.pow ewaB (ew "m"))) (.pow ewaY (ew "n"))
abbrev ewaConditions : List Condition := [.eq (ew "c") (.int 0), .eq (ew "i") (.int 0), .eq (ew "e") (.int 0), .ne (ew "b") (.int 0)]

/-- When the radicand is affine, use its square root as the coordinate. The
inverse polynomial expresses the affine weight without changing its power branch. -/
def rubi01_04_03Rule021EulerWeightedAffineRoot : CalculusRule :=
  { rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted with
  id := "integration.rubi01_04_03Rule021EulerWeightedAffineRoot"
  conditions := ewaConditions
  result := foldM (foldD (.int 2) (ew "b")) (ew "I1")
  integrals := [("I1", ewaResidual)]
  substs := [("I1", ewaS)] }

def rubi01_04_03Rule021EulerWeightedAffineRoot.heads : List HeadSemantics := []
local notation "chart" => rubi01_04_03Rule021EulerWeightedAffineRoot

private theorem euler_weighted_affine_real (E : HeadInterpretation ℝ) :
    (chart).HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E)) (ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E)) (chart).body := by
  simp only [CalculusRule.HoldsOnDomain, rubi01_04_03Rule021EulerWeightedAffineRoot,
    rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
    rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution]
  intro env hcs t hF
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let a := env "a"; let b := env "b"; let d := env "d"; let f := env "f"
  let g := env "g"; let h := env "h"; let m := env "m"; let n := env "n"
  let Q (x : ℝ) := a+b*x
  let S (x : ℝ) := Real.sqrt (Q x)
  let W (x : ℝ) := g+h*x
  let B (s : ℝ) := g+h*((s^2-a)/b)
  let Y (s : ℝ) := d+f*s
  have hc : env "c" = 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.eq (ew "c") (.int 0)) (by simp [ewaConditions])).2.2
  have hi : env "i" = 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.eq (ew "i") (.int 0)) (by simp [ewaConditions])).2.2
  have he : env "e" = 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.eq (ew "e") (.int 0)) (by simp [ewaConditions])).2.2
  have hb : b ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.ne (ew "b") (.int 0)) (by simp [ewaConditions])).2.2
  have hs : ∀ᶠ x in 𝓝 t, P.powDefined (W x) m ∧ 0 ≤ Q x ∧ P.powDefined (Y (S x)) n := by
    refine hF.mono fun x hx => ?_
    simpa [DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
      hc,hi,he,P,W,Y,S,Q,a,b,d,f,g,h,m,n, Real.rpow_natCast] using hx
  have ht := hs.self_of_nhds
  have hp := euler_affine_radicand_pos_of_eventually hb (hs.mono fun _ hx => hx.2.1)
  have hbv : B (S t) = W t := by
    dsimp [B,S,W]
    rw [Real.sq_sqrt hp.le]
    field_simp [hb]
    ring
  have dQ : HasDerivAt Q b t := by
    simpa [Q] using ((hasDerivAt_id' t).const_mul b).const_add a
  have dS : HasDerivAt S (b/(2*S t)) t := by
    exact ((Real.hasDerivAt_sqrt hp.ne').comp t dQ).congr_deriv (by rw [one_div, div_eq_mul_inv, mul_comm])
  have hn := ht.2.2
  have hm : P.powDefined (B (S t)) m := hbv ▸ ht.1
  have hOpen : ∀ᶠ s in 𝓝 (S t), P.powDefined (B s) m ∧ P.powDefined (Y s) n := by
    have hB : ContinuousAt B (S t) := by dsimp [B]; fun_prop
    have hY : ContinuousAt Y (S t) := by dsimp [Y]; fun_prop
    exact (hB.eventually (K.defined_nhds _ _ hm)).and (hY.eventually (K.defined_nhds _ _ hn))
  have hSub (x : ℝ) : substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" x = S x := by
    simp [substitutedValueAtWithPowers, evalWithPowers, Function.update, I, P,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, S, Q, a, b]
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    refine ⟨hs.mono (fun x hx q hq => ?_), ?_⟩
    · obtain rfl : ewaS = q := Option.some.inj hq
      simpa [DefinedWithPowers, evalWithPowers, Function.update, I, P, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, Q, a, b] using hx.2.1
    · change ∀ᶠ s in 𝓝 (substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" t), _
      rw [hSub]
      filter_upwards [hOpen] with s hss
      simp [DefinedWithPowers, evalWithPowers, Function.update, I, P, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, PowerExtension.realWithHeads,
        B,Y,a,b,d,f,g,h,m,n, Real.rpow_natCast] at hss hb ⊢
      exact ⟨⟨hb, hss.1⟩, hss.2⟩
  · intro Φ hΦ
    have hJ := hΦ ("I1", ewaResidual) (List.mem_singleton_self _)
    change HasDerivAt (Φ "I1") (evalWithPowers I P (Function.update env "x"
      (substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" t)) ewaResidual)
      (substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" t) at hJ
    rw [hSub] at hJ
    have hdJ : HasDerivAt (Φ "I1") (S t * P.pow (B (S t)) m * P.pow (Y (S t)) n) (S t) := by
      simpa [evalWithPowers, Function.update, I,P,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, B,Y,a,b,d,f,g,h,m,n,Real.rpow_natCast] using hJ
    have hd := hasDerivAt_euler_affine_root_pullback (S := S) (t := t) (B := fun s => P.pow (B s) m) hb
      (Real.sqrt_pos.2 hp).ne' dS hdJ
    refine ⟨.of_forall fun x => ?_, ?_⟩
    · simpa [DefinedWithPowers, evalWithPowers, Function.update, assignmentWithSubstitutedIntegralValuesWithPowers,
        I,P,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation,b] using hb
    · refine (hd.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
      · simp [evalWithPowers, Function.update, I,P,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, Real.rpow_natCast, hbv, hc,hi,he, W,Y,S,Q,a,b,d,f,g,h,m,n]
      · simp [evalWithPowers, Function.update, assignmentWithSubstitutedIntegralValuesWithPowers,
          substitutedValueAtWithPowers, I,P,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation,
          S,Q,a,b]

theorem rubi01_04_03Rule021EulerWeightedAffineRoot_holds_real :
    (chart).HoldsForAllExponentsWithHeads rubi01_04_03Rule021EulerWeightedAffineRoot.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule021EulerWeightedAffineRoot.heads],
    fun E _ => euler_weighted_affine_real E⟩

private theorem euler_weighted_affine_complex (E : HeadInterpretation ℂ) :
    (chart).HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex ["x", "I1"])
      (ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) .complex) (chart).body := by
  simp only [CalculusRule.HoldsOnDomain, rubi01_04_03Rule021EulerWeightedAffineRoot,
    rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
    rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution]
  intro env hcs t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  let a := env "a"; let b := env "b"; let d := env "d"; let f := env "f"
  let g := env "g"; let h := env "h"; let m := env "m"; let n := env "n"
  let Q (x : ℂ) := a+b*x
  let S (x : ℂ) := ComplexFunctions.sqrt (Q x)
  let W (x : ℂ) := g+h*x
  let B (s : ℂ) := g+h*((s^2-a)/b)
  let Y (s : ℂ) := d+f*s
  have hc : env "c" = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.eq (ew "c") (.int 0)) (by simp [ewaConditions])).2.2
  have hi : env "i" = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.eq (ew "i") (.int 0)) (by simp [ewaConditions])).2.2
  have he : env "e" = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.eq (ew "e") (.int 0)) (by simp [ewaConditions])).2.2
  have hb : b ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, b] using
      (hcs (.ne (ew "b") (.int 0)) (by simp [ewaConditions])).2.2
  have hs : ∀ᶠ x in 𝓝 t, P.powDefined (W x) m ∧ (Q x ∈ Complex.slitPlane ∨ Q x = 0) ∧ P.powDefined (Y (S x)) n := by
    refine hF.mono fun x hx => ?_
    simp [HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
      hc,hi,he,P,W,Y,S,Q,a,b,d,f,g,h,m,n, Complex.cpow_natCast] at hx ⊢
    exact hx
  have ht := hs.self_of_nhds
  have hp := euler_affine_radicand_slit_of_eventually hb (hs.mono fun _ hx => hx.2.1)
  have hbv : B (S t) = W t := by
    dsimp [B,S,W]
    rw [show ComplexFunctions.sqrt (a+b*t)^2 = a+b*t from Complex.cpow_ofNat_inv_pow _ 2]
    field_simp [hb]
    ring
  have dQ : HasDerivAt Q b t := by
    simpa [Q] using ((hasDerivAt_id' t).const_mul b).const_add a
  have hs0 : S t ≠ 0 := fun hz => Complex.slitPlane_ne_zero hp (by
    change Q t = 0
    rw [← show S t ^ 2 = Q t from Complex.cpow_ofNat_inv_pow _ 2, hz]; simp)
  have dS : HasDerivAt S (b/(2*S t)) t := by
    apply hasDerivAt_euler_affine_root (a := a) (b := b) (S := S) (t := t) ?_ hs0
      (.of_forall fun x => Complex.cpow_ofNat_inv_pow _ 2)
    exact dQ.differentiableAt.cpow_const (c := (2 : ℂ)⁻¹) hp
  have hn := ht.2.2
  have hm : P.powDefined (B (S t)) m := hbv ▸ ht.1
  have hOpen : ∀ᶠ s in 𝓝 (S t), P.powDefined (B s) m ∧ P.powDefined (Y s) n := by
    have hB : ContinuousAt B (S t) := by dsimp [B]; fun_prop
    have hY : ContinuousAt Y (S t) := by dsimp [Y]; fun_prop
    exact (hB.eventually (K.defined_nhds _ _ hm)).and (hY.eventually (K.defined_nhds _ _ hn))
  have hSub (x : ℂ) : substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" x = S x := by
    simp [substitutedValueAtWithPowers, evalWithPowers, Function.update, I, P,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, S, Q, a, b]
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    refine ⟨hs.mono (fun x hx q hq => ?_), ?_⟩
    · obtain rfl : ewaS = q := Option.some.inj hq
      simpa [HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update, I, P, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, Q, a, b] using hx.2.1
    · change ∀ᶠ s in 𝓝 (substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" t), _
      rw [hSub]
      filter_upwards [hOpen] with s hss
      simp [HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update, I, P, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, PowerExtension.complexWithHeads,
        B,Y,a,b,d,f,g,h,m,n, Complex.cpow_natCast] at hss hb ⊢
      exact ⟨⟨hb, hss.1⟩, hss.2⟩
  · intro Φ hΦ
    have hJ := hΦ ("I1", ewaResidual) (List.mem_singleton_self _)
    change HasDerivAt (Φ "I1") (evalWithPowers I P (Function.update env "x"
      (substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" t)) ewaResidual)
      (substitutedValueAtWithPowers I P env [("I1", ewaS)] "x" "I1" t) at hJ
    rw [hSub] at hJ
    have hdJ : HasDerivAt (Φ "I1") (S t * P.pow (B (S t)) m * P.pow (Y (S t)) n) (S t) := by
      simpa [evalWithPowers, Function.update, I,P,FieldInterpretation.complex,FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, B,Y,a,b,d,f,g,h,m,n,Complex.cpow_natCast] using hJ
    have hd := hasDerivAt_euler_affine_root_pullback (S := S) (t := t) (B := fun s => P.pow (B s) m) hb
      hs0 dS hdJ
    refine ⟨.of_forall fun x => ?_, ?_⟩
    · simpa [HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, Function.update, assignmentWithSubstitutedIntegralValuesWithPowers,
        I,P,FieldInterpretation.complex,FieldInterpretation.withHeadInterpretation,b] using hb
    · refine (hd.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
      · simp [evalWithPowers, Function.update, I,P,FieldInterpretation.complex,FieldInterpretation.withHeadInterpretation,
          PowerExtension.complexWithHeads, Complex.cpow_natCast, hbv, hc,hi,he, W,Y,S,Q,a,b,d,f,g,h,m,n]
      · simp [evalWithPowers, Function.update, assignmentWithSubstitutedIntegralValuesWithPowers,
          substitutedValueAtWithPowers, I,P,FieldInterpretation.complex,FieldInterpretation.withHeadInterpretation,
          S,Q,a,b]

theorem rubi01_04_03Rule021EulerWeightedAffineRoot_holds_complex :
    (chart).HoldsForAllExponentsWithHeads rubi01_04_03Rule021EulerWeightedAffineRoot.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule021EulerWeightedAffineRoot.heads],
    fun E _ => ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim,
      euler_weighted_affine_complex E⟩⟩

end OSR.Rubi
