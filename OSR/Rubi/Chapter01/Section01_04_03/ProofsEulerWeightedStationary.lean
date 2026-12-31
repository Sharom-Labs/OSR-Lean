module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedParts
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionAtConstantSource
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.EulerWeightedParts
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv


@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted

abbrev ewsConditions : List Condition := [eulerZero "e", .or (eulerZero "f") (eulerZero "b"),
  .or (eulerZero "f") (eulerZero "c")]

/-- Integrate the constant when the weight and Euler coordinate are both constant. -/
def rubi01_04_03Rule021EulerWeightedConstant : CalculusRule := { written with
  id := "integration.rubi01_04_03Rule021EulerWeightedConstant"
  shape := .antideriv
  conditions := ewsConditions ++ [eulerZero "h", eulerZero "i"]
  result := foldM (ew "x") (written).body
  integrals := []
  substs := [] }

def rubi01_04_03Rule021EulerWeightedConstant.heads : List HeadSemantics := []
local notation "constantChart" => rubi01_04_03Rule021EulerWeightedConstant

private theorem weighted_stationary_parameters {𝕜 : Type} {env : String → 𝕜} [Zero 𝕜]
    {C : Condition → Prop} (hz : ∀ s, C (eulerZero s) → env s = 0)
    (ho : ∀ x y, C (.or x y) → C x ∨ C y)
    (hc : ∀ c ∈ ewsConditions, C c) : env "e" = 0 ∧ (env "f" = 0 ∨ env "b" = 0 ∧ env "c" = 0) := by
  have he := hc (eulerZero "e") (by simp [ewsConditions])
  have hb := hc (.or (eulerZero "f") (eulerZero "b")) (by simp [ewsConditions])
  have hc' := hc (.or (eulerZero "f") (eulerZero "c")) (by simp [ewsConditions])
  exact ⟨hz _ he, or_and_left.mpr ⟨(ho _ _ hb).imp (hz _) (hz _), (ho _ _ hc').imp (hz _) (hz _)⟩⟩

private theorem weighted_constant_value {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜)
    (he : env "e" = 0) (h : env "f" = 0 ∨ env "b" = 0 ∧ env "c" = 0)
    (hh : env "h" = 0) (hi : env "i" = 0) (x y : 𝕜) :
    evalWithPowers I P (Function.update env "x" x) (written).body =
      evalWithPowers I P (Function.update env "x" y) (written).body := by
  rcases h with hf | ⟨hb,hc⟩ <;>
    simp [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      evalWithPowers, Function.update, he, hh, hi, *]

theorem rubi01_04_03Rule021EulerWeightedConstant_holds_real :
    (constantChart).HoldsForAllExponentsWithHeads rubi01_04_03Rule021EulerWeightedConstant.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule021EulerWeightedConstant.heads], ?_⟩
  intro E _
  apply holds_constant_body_primitive (r := constantChart) rfl (fun _ _ h => ⟨trivial,h⟩) ?_ (fun _ _ => rfl)
  intro env hc
  have hz (s : String) (h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (eulerZero s)) : env s = 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h.2.2
  obtain ⟨he,h⟩ := weighted_stationary_parameters hz (fun _ _ h => h)
    (fun c hc' => hc c (List.mem_append_left _ hc'))
  exact weighted_constant_value _ _ _ he h (hz _ (hc _ (by simp [rubi01_04_03Rule021EulerWeightedConstant, ewsConditions])))
    (hz _ (hc _ (by simp [rubi01_04_03Rule021EulerWeightedConstant, ewsConditions])))

theorem rubi01_04_03Rule021EulerWeightedConstant_holds_complex :
    (constantChart).HoldsForAllExponentsWithHeads rubi01_04_03Rule021EulerWeightedConstant.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule021EulerWeightedConstant.heads], ?_⟩
  intro E _
  refine ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim, ?_⟩
  apply holds_constant_body_primitive (r := constantChart) rfl (fun _ _ h => ⟨trivial,h⟩) ?_ (fun _ _ => rfl)
  intro env hc
  have hz (s : String) (h : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (eulerZero s)) : env s = 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using h.2.2
  obtain ⟨he,h⟩ := weighted_stationary_parameters hz (fun _ _ h => h)
    (fun c hc' => hc c (List.mem_append_left _ hc'))
  exact weighted_constant_value _ _ _ he h (hz _ (hc _ (by simp [rubi01_04_03Rule021EulerWeightedConstant, ewsConditions])))
    (hz _ (hc _ (by simp [rubi01_04_03Rule021EulerWeightedConstant, ewsConditions])))

abbrev ewsDisc := foldS (foldM (foldM (.int 4) (ew "i")) (ew "g")) (.pow (ew "h") (.int 2))
abbrev ewsSlope := foldA (ew "h") (foldM (foldM (.int 2) (ew "i")) (ew "x"))
abbrev ewsM1 := foldA (ew "m") (.int 1)
abbrev ewsD (raise : Bool) := if raise then foldM ewsM1 ewsDisc else foldM (foldM (.int 2) (ew "i")) ewOrder
abbrev ewsFactor (raise : Bool) := if raise then
  foldM (foldM (.int 2) (ew "i")) (foldA (foldM (.int 2) (ew "m")) (.int 3))
  else foldM (ew "m") ewsDisc
abbrev ewsShift (raise : Bool) := foldM (.pow ewWeightBase (if raise then ewsM1 else foldS (ew "m") (.int 1)))
  (.pow eulerFoldY (ew "n"))
abbrev ewsBoundary (raise : Bool) := foldD (if raise then .app1 .neg (foldM ewsSlope (ewsShift true))
  else foldM ewsSlope (written).body) (ewsD raise)

/-- A stationary Euler factor remains unchanged in either recurrence for the quadratic weight. -/
def eulerWeightedStationaryRecurrence (raise : Bool) : CalculusRule := { written with
  id := if raise then "integration.rubi01_04_03Rule021EulerWeightedStationaryRaise"
    else "integration.rubi01_04_03Rule021EulerWeightedStationaryLower"
  shape := .antiderivRec
  conditions := ewsConditions ++ [.ne (ewsD raise) (.int 0)]
  result := foldA (ewsBoundary raise) (foldM (foldD (ewsFactor raise) (ewsD raise)) (ew "I1"))
  integrals := [("I1", ewsShift raise)]
  substs := [] }

private theorem euler_weighted_stationary_recurrence {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (raise : Bool) :
    ReductionHoldsForAllExponents I P "x" (eulerWeightedStationaryRecurrence raise).conditions
      (eulerWeightedStationaryRecurrence raise).body (eulerWeightedStationaryRecurrence raise).result
      (eulerWeightedStationaryRecurrence raise).integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hcs t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let g := env "g"; let h := env "h"; let i := env "i"
  let m := env "m"; let n := env "n"
  let W (x : 𝕜) := g+h*x+i*x^2
  let Q (x : 𝕜) := a+b*x+c*x^2
  let Y (x : 𝕜) := P.pow (d+e*x+f*I.root (Q x) 2) n
  have hz (s : String) (h : ConditionHolds I P env (eulerZero s)) : env s = 0 := by
    simpa [exprValue] using h.2.2
  have hmem (k : Condition) (hk : k ∈ ewsConditions ++ [.ne (ewsD raise) (.int 0)]) : ConditionHolds I P env k := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hk
    exact hcs.conditionHolds_of_mem j hj
  obtain ⟨he,hs⟩ := weighted_stationary_parameters hz (fun _ _ h => h)
    (fun k hk => hmem k (List.mem_append_left _ hk))
  have hconst (x : 𝕜) : Y x = Y t := by
    rcases hs with hf | ⟨hb,hc⟩ <;> simp [Y,Q,e,he,f,b,c, *]
  have dY : HasDerivAt Y 0 t := (hasDerivAt_const t (Y t)).congr_of_eventuallyEq (.of_forall hconst)
  have hWt (x : 𝕜) (hx : TermIsDefined I P (Function.update env "x" x) (written).body) : P.powDefined (W x) m := by
    simpa [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, TermIsDefined,
      exprValue, Function.update, L.pow.pow_two, W,g,h,i,m] using hx.1.2.2
  have htest := (hmem (.ne (ewsD raise) (.int 0)) (List.mem_append_right _ (List.mem_singleton_self _))).2.2
  have hD : (if raise then (m+1)*(4*i*g-h^2) else 2*i*(2*m+1)) ≠ 0 := by
    cases raise <;> simpa [ewsD, exprValue, evalWithPowers, L.pow.pow_two, g,h,i,m] using htest
  let A (x : 𝕜) := if raise then -(h+2*i*x)*(P.pow (W x) (m+1)*Y x)/((m+1)*(4*i*g-h^2))
    else (h+2*i*x)*(P.pow (W x) m*Y x)/(2*i*(2*m+1))
  let k := if raise then (2*i*(2*m+3))/((m+1)*(4*i*g-h^2)) else m*(4*i*g-h^2)/(2*i*(2*m+1))
  let R (x : 𝕜) := P.pow (W x) (if raise then m+1 else m-1)*Y x
  have dA : HasDerivAt A (P.pow (W t) m * Y t - k*R t) t := by
    cases raise
    · exact hasDerivAt_euler_stationary_lower L.pow hD (hWt t hF.self_of_nhds) dY
    · exact hasDerivAt_euler_stationary_raise L.pow hD (hWt t hF.self_of_nhds) dY
  have hBody (x : 𝕜) : exprValue I P (Function.update env "x" x) (written).body = P.pow (W x) m * Y x := by
    simp [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      exprValue, evalWithPowers, Function.update, L.pow.pow_two, W,Y,Q,a,b,c,d,e,f,g,h,i,m,n]
  have hR (x : 𝕜) : exprValue I P (Function.update env "x" x) (ewsShift raise) = R x := by
    cases raise <;> simp [exprValue, evalWithPowers, Function.update, L.pow.pow_two, R,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n]
  refine ⟨A, _, k, dA, ?_, ?_⟩
  · change exprValue I P (Function.update env "x" t) (written).body =
      P.pow (W t) m*Y t-k*R t + k*exprValue I P (Function.update env "x" t) (ewsShift raise)
    rw [hBody, hR, sub_add_cancel]
  · filter_upwards [hF] with x hx
    have hwp : P.powDefined (W x) (m+1) := L.pow.defined_add_one (hWt x hx)
    have hwm : P.powDefined (W x) (m-1) := L.pow.defined_sub_one (hWt x hx)
    cases raise <;> simp [eulerWeightedStationaryRecurrence, ewsBoundary, ewsD, ewsFactor, TermIsDefined, exprValue,
      evalWithPowers, DefinedWithPowers, Expr.closed, Function.update, assignmentWithIntegralValues,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      L.pow.pow_two, A,k,W,Y,Q,a,b,c,d,e,f,g,h,i,m,n] at hx hD hwp hwm ⊢
    · exact ⟨⟨hwm, hx.2⟩, hx, hD⟩
    · exact ⟨⟨hwp, hx.2⟩, ⟨⟨hwp, hx.2⟩, hD⟩, by ring⟩

def rubi01_04_03Rule021EulerWeightedStationaryLower : CalculusRule := eulerWeightedStationaryRecurrence false
def rubi01_04_03Rule021EulerWeightedStationaryRaise : CalculusRule := eulerWeightedStationaryRecurrence true

theorem rubi01_04_03Rule021EulerWeightedStationaryLower_holds_real :
    rubi01_04_03Rule021EulerWeightedStationaryLower.HoldsForAllExponents .real :=
  euler_weighted_stationary_recurrence InterpretationLaws.real false

theorem rubi01_04_03Rule021EulerWeightedStationaryRaise_holds_real :
    rubi01_04_03Rule021EulerWeightedStationaryRaise.HoldsForAllExponents .real :=
  euler_weighted_stationary_recurrence InterpretationLaws.real true

theorem rubi01_04_03Rule021EulerWeightedStationaryLower_holds_complex :
    rubi01_04_03Rule021EulerWeightedStationaryLower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide)
      (euler_weighted_stationary_recurrence InterpretationLaws.complex false)

theorem rubi01_04_03Rule021EulerWeightedStationaryRaise_holds_complex :
    rubi01_04_03Rule021EulerWeightedStationaryRaise.HoldsForAllExponents .complex := .of_off_all_cuts (by decide)
      (euler_weighted_stationary_recurrence InterpretationLaws.complex true)

/-- The remaining repeated weight at the logarithmic order has a primitive
using the unchanged weight as the logarithm argument. -/
def rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog : CalculusRule := { written with
  id := "integration.rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog"
  shape := .antideriv
  conditions := ewsConditions ++ [.ne (ew "i") (.int 0), .eq ewsDisc (.int 0), .eq ewOrder (.int 0)]
  result := foldD (foldM (foldM (foldA (ew "x") (foldD (ew "h") (foldM (.int 2) (ew "i"))))
    (written).body) (.app1 .ln ewWeightBase)) (.int 2)
  integrals := []
  substs := [] }

local notation "repeatedLog" => rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog

private theorem euler_weighted_stationary_repeated_log {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (Dlog : ∀ {w m : 𝕜}, 2*m+1 = 0 → P.powDefined w m → I.lnDefined w ∧ HasDerivAt I.ln w⁻¹ w) :
    AntiderivativeHoldsForAllExponents I P "x" (repeatedLog).conditions (repeatedLog).body (repeatedLog).result := by
  intro env hc t hF
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let g := env "g"; let h := env "h"; let i := env "i"
  let m := env "m"; let n := env "n"
  let W (x : 𝕜) := g+h*x+i*x^2
  let Q (x : 𝕜) := a+b*x+c*x^2
  let Y (x : 𝕜) := P.pow (d+e*x+f*I.root (Q x) 2) n
  have hz (s : String) (hs : ConditionHoldsWithPowers I P env (eulerZero s)) : env s = 0 := by
    simpa [evalWithPowers] using hs.2.2
  obtain ⟨he,hs⟩ := weighted_stationary_parameters hz (fun _ _ h => h)
    (fun k hk => hc k (List.mem_append_left _ hk))
  have hi := (hc (.ne (ew "i") (.int 0)) (by simp [rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog, ewsConditions])).2.2
  have hd := (hc (.eq ewsDisc (.int 0)) (by simp [rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog, ewsConditions])).2.2
  have hm := (hc (.eq ewOrder (.int 0)) (by simp [rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog, ewsConditions])).2.2
  simp [evalWithPowers, L.pow.pow_two, ← show i = env "i" from rfl, ← show g = env "g" from rfl,
    ← show h = env "h" from rfl, ← show m = env "m" from rfl] at hi hd hm
  have hconst (x : 𝕜) : Y x = Y t := by
    rcases hs with hf | ⟨hb,hc⟩ <;> simp [Y,Q,e,he,f,b,c, *]
  have dY : HasDerivAt Y 0 t := (hasDerivAt_const t (Y t)).congr_of_eventuallyEq (.of_forall hconst)
  have hsource := hF.mono fun x hx => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hx
  have hW (x : 𝕜) (hx : TermIsDefined I P (Function.update env "x" x) (written).body) : P.powDefined (W x) m := by
    simpa [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, TermIsDefined,
      exprValue, Function.update, L.pow.pow_two, W,g,h,i,m] using hx.1.2.2
  refine ⟨hsource.mono (fun x hx => ?_), ?_⟩
  · apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have hL := (Dlog hm (hW x hx)).1
    simp [rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog, DefinedWithPowers, TermIsDefined, exprValue, evalWithPowers,
      Function.update, L.pow.pow_two, W,g,h,i,hi] at hL ⊢
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hx, hL⟩
  · have hp := hW t hsource.self_of_nhds
    have hderiv := hasDerivAt_euler_stationary_repeated_weight L.pow hi hd hm hp dY (Dlog hm hp).2
    simp_rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      exprValue, evalWithPowers, Function.update, L.pow.pow_two, W,Y,Q,a,b,c,d,e,f,g,h,i,m,n] using hderiv

theorem rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog_holds_real :
    (repeatedLog).HoldsForAllExponents .real := by
  apply euler_weighted_stationary_repeated_log InterpretationLaws.real
  intro w m hm hw
  have hp : 0 < w := hw.resolve_right fun hn => by
    obtain ⟨j, hj⟩ := hn.2
    rw [hj] at hm
    have hh : (2 : ℤ)*j+1 = 0 := by exact_mod_cast hm
    omega
  exact ⟨hp, Real.hasDerivAt_log hp.ne'⟩

theorem rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog_holds_complex :
    (repeatedLog).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  apply euler_weighted_stationary_repeated_log InterpretationLaws.complex
  intro w m hm hw
  have hp : w ∈ Complex.slitPlane := hw.resolve_right fun hn => by
    obtain ⟨j, hj⟩ := hn.2
    rw [hj] at hm
    have hh : (2 : ℝ)*(j : ℝ)+1 = 0 := by
      simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hm
    have hz : (2 : ℤ)*j+1 = 0 := by exact_mod_cast hh
    omega
  exact ⟨Complex.slitPlane_ne_zero hp, Complex.hasDerivAt_log hp⟩

end OSR.Rubi
