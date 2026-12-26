module

public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRule011
import OSR.FractionalPower.WithExt
import OSR.Toolkit.CosecantAppellComplex
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

def cosecantPhase : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
def cosecantRadicand (j : ℤ) : Expr :=
  .app2 .div (.app2 .add (.int 1) (.app2 .mul (.int j) (.app1 .csc cosecantPhase))) (.int 2)
def cosecantPowerBase : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc cosecantPhase))
def cosecantPowerAnchor (j : ℤ) : Expr := .app2 .add (.var "a") (.app2 .mul (.int j) (.var "b"))
def cosecantNormalizedBase (j : ℤ) : Expr := .app2 .div cosecantPowerBase (cosecantPowerAnchor j)

/-- Appell F₁ at either cosecant extremum, with a branch-preserving power ratio. -/
def cosecantPowerAppellComplexResult (j : ℤ) : Expr :=
  let σ := Expr.int j
  let U := cosecantPowerBase
  let A := cosecantPowerAnchor j
  let G := cosecantNormalizedBase j
  let R := cosecantRadicand j
  let u := Expr.app2 .div (.app1 .cot cosecantPhase) (.app2 .root R (.int 2))
  let w := Expr.pow u (.int 2)
  let r := Expr.app2 .div (.app1 .neg (.app2 .mul σ (.var "b"))) (.app2 .mul (.int 2) A)
  let X := Expr.app2 .mul r w
  let Y := Expr.app2 .mul (.app2 .div (.int (-1)) (.int 4)) w
  let C := Expr.app2 .add (.var "A") (.app2 .mul σ (.var "B"))
  let D := Expr.app2 .div (.app2 .mul σ (.var "B")) (.int 2)
  let m := Expr.var "m"
  let F := fun a => Expr.head ⟨"rubi1", "AppellF1"⟩ (.args
    [a,.app1 .neg m,.app2 .div (.int 1) (.int 2),.app2 .add a (.int 1),X,Y])
  let L := Expr.app2 .mul u (F (.app2 .div (.int 1) (.int 2)))
  let M := Expr.app2 .mul (.app2 .div (.pow u (.int 3)) (.int 3)) (F (.app2 .div (.int 3) (.int 2)))
  .app2 .mul (.app2 .mul (.app2 .div (.app1 .neg σ) (.var "f")) (.app2 .div (.pow U m) (.pow G m)))
    (.app2 .add (.app2 .mul C L) (.app2 .mul D M))

def cosecantPowerAppellComplexVariant (j : ℤ) (id : String) : CalculusRule :=
  let R := rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm
  { R with
    id := id
    conditions := (R.conditions.drop 1).take 1 ++ (R.conditions.drop 4).take 1 ++
      [Condition.ne (.var "b") (.int 0), Condition.nint (.var "m")]
    result := cosecantPowerAppellComplexResult j
    offCutComplex := [cosecantRadicand j,cosecantNormalizedBase j] }

private theorem cosecant_power_appell_complex_cuts {j : ℤ} (hj : (j:ℂ)^2 = 1) (id : String) (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      (cosecantPowerAppellComplexVariant j id).conditions (cosecantPowerAppellComplexVariant j id).body
      (cosecantPowerAppellComplexVariant j id).offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF x hx => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have h2 : intValue? (2:ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp [cosecantPowerAppellComplexVariant,rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex,h2] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, he : env "e" = e, hf : env "f" = f at *
  obtain ⟨hab,hf0,hb0,_⟩ := hcs
  have hσ0 : (j:ℂ) ≠ 0 := fun h => by simp [h] at hj
  have hA : a+(j:ℂ)*b ≠ 0 := fun h => hab (by linear_combination (a-(j:ℂ)*b)*h+b^2*hj)
  have hs := hF.1.1
  have hk := cosecant_hasNonzeroDerivativeNear hf0 hs
  simp only [cosecantPowerAppellComplexVariant,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [cosecantRadicand,cosecantNormalizedBase,cosecantPowerBase,cosecantPowerAnchor,cosecantPhase,DefinedWithPowers,
        evalWithPowers,FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hv,ha,hb,he,hf,hA], .inl ?_⟩
  · refine ((hk.const_mul (c := (j:ℂ)/2) (div_ne_zero hσ0 two_ne_zero)).const_add (2⁻¹)).congr fun v => ?_
    simp [cosecantRadicand,cosecantPhase,evalWithPowers,FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,he,hf]
    ring
  · refine ((hk.const_mul (c := b/(a+(j:ℂ)*b)) (div_ne_zero hb0 hA)).const_add (a/(a+(j:ℂ)*b))).congr fun v => ?_
    simp [cosecantNormalizedBase,cosecantPowerBase,cosecantPowerAnchor,cosecantPhase,evalWithPowers,
      FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,ha,hb,he,hf]
    ring

set_option maxHeartbeats 400000 in
private theorem cosecant_power_appell_complex_holds {j : ℤ} (hj : (j:ℂ)^2 = 1) (id : String) :
    (cosecantPowerAppellComplexVariant j id).HoldsForAllExponentsWithHeads [appellF1] .complex := by
  let R := cosecantPowerAppellComplexVariant j id
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative (r := R) rfl rfl
    (by simp [R,cosecantPowerAppellComplexVariant]) appellF1_allHeadsHaveMeaning_complex
    (fun E _ => cosecant_power_appell_complex_cuts hj id E) fun E hE env hcs t hF hC => ?_
  have H := AppellF1DerivativeLaws.complex (by simp) hE
  have hvF : ∀ a b c d x y, E.head ⟨"rubi1","AppellF1"⟩ [a,b,c,d,x,y] = appellF1 a b c x y := H.head
  have hdF : ∀ a b c d x y, E.headDefined ⟨"rubi1","AppellF1"⟩ [a,b,c,d,x,y] ↔
      AppellF1Domain (fun z => 1-z ∈ Complex.slitPlane) a b c d x y := H.dom
  have K := PowerDerivativeLaws.complexWithHeads E
  have h2 : intValue? (2:ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h3 : intValue? (3:ℂ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hp3 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 3 = z^3 := by simpa using K.pow_int z 3
  simp [R,cosecantPowerAppellComplexVariant,cosecantPowerAppellComplexResult,
    rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,
    cosecantPhase,cosecantRadicand,cosecantNormalizedBase,cosecantPowerBase,cosecantPowerAnchor,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,K.pow_two,hp3,h2,h3,hvF,hdF,ComplexFunctions.csc,one_div] at hcs hF hC ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "A" = c, env "B" = d, env "m" = m at *
  obtain ⟨hab,hf,hb,hm⟩ := hcs
  let Z := fun v => (Complex.sin (e+f*v))⁻¹
  let U := fun v => a+b*Z v
  let A := a+(j:ℂ)*b
  let G := fun v => U v/A
  let B := fun v => (1+(j:ℂ)*Z v)/2
  let u := fun v => Complex.cot (e+f*v)/ComplexFunctions.sqrt (B v)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e+f*v) ≠ 0 := hF.1.1
  have hA : A ≠ 0 := fun h => hab (by dsimp [A] at h; linear_combination (a-(j:ℂ)*b)*h+b^2*hj)
  have hU : ∀ᶠ v in 𝓝 t, U v ∈ Complex.slitPlane := hF.1.2.mono fun v hv => by
    rcases hv with hv | ⟨_,k,hk⟩
    · exact hv
    · exact (hm k ((intValue?_eq_some_iff _ _).2 hk)).elim
  have hG : ∀ᶠ v in 𝓝 t, G v ∈ Complex.slitPlane := hC.2
  have hB : ∀ᶠ v in 𝓝 t, B v ∈ Complex.slitPlane := hC.1
  have hder {c d m : ℂ} (v : ℂ) (hs' : Complex.sin (e+f*v) ≠ 0) (hU' : U v ∈ Complex.slitPlane)
      (hG' : G v ∈ Complex.slitPlane) (hB' : B v ∈ Complex.slitPlane) :=
    hasDerivAt_cosecant_appell_complex H (c := c) (d := d) (m := m) hj hf hA hs' hU' hG' hB'
  have hdom (r : ℂ) (hr : r = 2⁻¹ ∨ r = 3/2) : ∀ᶠ v in 𝓝 t,
      AppellF1Domain (fun z => 1-z ∈ Complex.slitPlane) r (-m) 2⁻¹ (r+1)
        (-(↑j*b)/(2*A)*(u v)^2) (-1/4*(u v)^2) := by
    filter_upwards [hs,hU,hG,hB] with v h1 h2 h3 h4
    have hd := (hder (c := c) (d := d) (m := m) v h1 h2 h3 h4).1
    refine ⟨rfl,half_not_nonpositive_integer (by simpa [div_eq_mul_inv] using hr),.inl ?_,.inl ?_⟩
    · simpa only [u,B,A,Z,Complex.cot_eq_cos_div_sin,div_eq_mul_inv,neg_mul] using hd.1
    · simpa only [u,B,Z,Complex.cot_eq_cos_div_sin,div_eq_mul_inv] using hd.2
  have hGd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (G v) m := hG.mono fun _ h => .inl h
  have hGn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).pow (G v) m ≠ 0 :=
    hG.mono fun _ h => Complex.cpow_ne_zero_iff.2 (.inl (Complex.slitPlane_ne_zero h))
  have hBd : ∀ᶠ v in 𝓝 t, B v ∈ Complex.slitPlane ∨ 1+(j:ℂ)*Z v = 0 := hB.mono fun _ h => .inl h
  have hBn : ∀ᶠ v in 𝓝 t, ComplexFunctions.sqrt (B v) ≠ 0 := hB.mono fun _ h => complex_sqrt_ne_zero h
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hf | exact hs | exact hF.1.2 | exact hA | exact hGd | exact hGn | exact hBd | exact hBn | exact hdom _ (.inl rfl) | exact hdom _ (.inr rfl)
  · simpa only [PowerExtension.complexWithHeads,Complex.cot_eq_cos_div_sin,div_eq_mul_inv,neg_mul,neg_neg,neg_div] using
      (hder (c := c) (d := d) (m := m) t hs.self_of_nhds hU.self_of_nhds hG.self_of_nhds hB.self_of_nhds).2

/-- A concrete local domain for each complex chart, including the chart cuts. -/
def CosecantPowerAppellComplexExample (j : ℤ) (R : CalculusRule) : Prop :=
    let env : String → ℂ := fun s => if s = "e" then (j:ℂ)*Real.pi/2 else if s = "a" then 2 else
      if s = "m" then Complex.I else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) R.body) ∧
      ∀ d ∈ R.offCutComplex, ∀ᶠ v in 𝓝 (0:ℂ),
        evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) d ∈ Complex.slitPlane

private theorem cosecant_power_appell_complex_instance {j : ℤ} (hj : j = 1 ∨ j = -1) (id : String) :
    CosecantPowerAppellComplexExample j (cosecantPowerAppellComplexVariant j id) := by
  unfold CosecantPowerAppellComplexExample
  dsimp only
  let s := fun v : ℂ => Complex.sin ((j:ℂ)*Real.pi/2+v)
  have hs : s 0 = j := by
    rcases hj with rfl | rfl
    · simp [s,Complex.sin_pi_div_two]
    · simp [s,show -(Real.pi:ℂ)/2 = -((Real.pi:ℂ)/2) by ring,Complex.sin_pi_div_two]
  have hc : ContinuousAt s 0 := Complex.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
  have h0 : s 0 ≠ 0 := by rw [hs]; rcases hj with rfl|rfl <;> norm_num
  have hs' : ∀ᶠ v in 𝓝 (0:ℂ), s v ≠ 0 := hc.eventually_ne h0
  have hU := ((hc.inv₀ h0).const_add 2).eventually_mem (s := Complex.slitPlane) (Complex.isOpen_slitPlane.mem_nhds (by
    change 2+(s 0)⁻¹ ∈ Complex.slitPlane
    rw [hs]; rcases hj with rfl|rfl <;> norm_num [Complex.mem_slitPlane_iff]))
  have hR := (((hc.inv₀ h0).const_mul (j:ℂ)).const_add 1).div_const 2 |>.eventually_mem
    (s := Complex.slitPlane) (Complex.isOpen_slitPlane.mem_nhds (by
      change (1+(j:ℂ)*(s 0)⁻¹)/2 ∈ Complex.slitPlane
      rw [hs]; rcases hj with rfl|rfl <;> norm_num [Complex.mem_slitPlane_iff]))
  have hG := ((hc.inv₀ h0).const_add 2).div_const (2+(j:ℂ)) |>.eventually_mem
    (s := Complex.slitPlane) (Complex.isOpen_slitPlane.mem_nhds (by
      change (2+(s 0)⁻¹)/(2+(j:ℂ)) ∈ Complex.slitPlane
      rw [hs]; rcases hj with rfl|rfl <;> norm_num [Complex.mem_slitPlane_iff]))
  have h2 : intValue? (2:ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have K := PowerDerivativeLaws.complex
  refine ⟨?_, ?_, ?_⟩
  · norm_num [cosecantPowerAppellComplexVariant,rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,h2,FieldInterpretation.complex]
    intro k hk
    have h := congrArg Complex.im ((intValue?_eq_some_iff _ _).1 hk)
    simp at h
  · filter_upwards [hs',hU] with v h1 h2'
    simp [cosecantPowerAppellComplexVariant,rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,
      DefinedWithPowers,evalWithPowers,FieldInterpretation.complex,ComplexFunctions.csc,PowerExtension.complex,s,h1] at *
    exact .inl h2'
  · intro d hd
    simp only [cosecantPowerAppellComplexVariant,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · simpa [cosecantRadicand,cosecantPhase,evalWithPowers,FieldInterpretation.complex,ComplexFunctions.csc,s] using hR
    · simpa [cosecantNormalizedBase,cosecantPowerBase,cosecantPowerAnchor,cosecantPhase,
        evalWithPowers,FieldInterpretation.complex,ComplexFunctions.csc,s] using hG

/-- Appell F₁ chart anchored at cosecant 1; the power quotient preserves the branch. -/
def rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive : CalculusRule :=
  cosecantPowerAppellComplexVariant (1) "integration.rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive"

noncomputable def rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive.heads : List HeadSemantics := [appellF1]

theorem rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive_holds_complex :
    rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive.HoldsForAllExponentsWithHeads
      rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive.heads .complex :=
  cosecant_power_appell_complex_holds (j := (1)) (by norm_num) _

/-- At phase 1·π/2, the normalized power base and the square-root argument are both one. -/
theorem rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive_instance :
    CosecantPowerAppellComplexExample (1) rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive :=
  cosecant_power_appell_complex_instance (j := (1)) (.inl rfl) "integration.rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexPositive"

/-- Appell F₁ chart anchored at cosecant -1; the power quotient preserves the branch. -/
def rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative : CalculusRule :=
  cosecantPowerAppellComplexVariant (-1) "integration.rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative"

noncomputable def rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative.heads : List HeadSemantics := [appellF1]

theorem rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative_holds_complex :
    rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative.HoldsForAllExponentsWithHeads
      rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative.heads .complex :=
  cosecant_power_appell_complex_holds (j := (-1)) (by norm_num) _

/-- At phase -1·π/2, the normalized power base and the square-root argument are both one. -/
theorem rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative_instance :
    CosecantPowerAppellComplexExample (-1) rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative :=
  cosecant_power_appell_complex_instance (j := (-1)) (.inr rfl) "integration.rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormComplexNegative"

end OSR.Rubi
