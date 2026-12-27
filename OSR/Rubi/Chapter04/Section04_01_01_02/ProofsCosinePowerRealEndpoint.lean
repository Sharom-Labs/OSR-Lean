module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRule037
import OSR.Toolkit.AffineSineEndpointAppell
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace CosinePowerEndpointExpr

def plus : Expr → Expr → Expr := .app2 .add
def times : Expr → Expr → Expr := .app2 .mul
def neg (x : Expr) : Expr := times (.int (-1)) x
def minus (x y : Expr) : Expr := plus x (neg y)
def inv (x : Expr) : Expr := .pow x (.int (-1))
def over (x y : Expr) : Expr := times x (inv y)
def abs (x : Expr) : Expr := .app1 .abs x
def phase : Expr := plus (.var "e") (times (.var "f") (.var "x"))
def sine : Expr := .app1 .sin phase
def cosine : Expr := .app1 .cos phase
def affine (s : Expr) : Expr := plus (.var "a") (times (.var "b") s)
def sign (x : Expr) : Expr := over x (abs x)
def endpoint : Expr := sign (times (.var "b") (affine sine))
def cosineSign : Expr := sign cosine
def width : Expr := minus (.int 1) (times endpoint sine)
def anchorVal : Expr := plus (.var "a") (times endpoint (.var "b"))
def q : Expr := over (minus (.var "p") (.int 1)) (.int 2)
def firstParameter : Expr := over (plus (.var "p") (.int 1)) (.int 2)
def primitive : Expr :=
  let F := Expr.head ⟨"rubi1", "AppellF1"⟩ (.args [firstParameter, neg q, neg (.var "m"), plus firstParameter (.int 1),
    times (inv (.int 2)) width, times (over (times endpoint (.var "b")) anchorVal) width])
  let scale := over (times (times (times (times (neg endpoint) cosineSign)
    (.pow (times (.var "g") cosineSign) (.var "p"))) (.pow (.int 2) q)) (.pow anchorVal (.var "m"))) (.var "f")
  times scale (times (over (.pow width firstParameter) firstParameter) F)

end CosinePowerEndpointExpr

open CosinePowerEndpointExpr

/-- Choose the `+1` or `-1` sine endpoint by the sign of `b (a + b sin)`.
The first Appell parameter must not be a pole. -/
def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint : CalculusRule :=
  { rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm with
    id := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "RealEndpoint"
    conditions := .or (.nint firstParameter) (.gt firstParameter (.int 0)) :: rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions
    result := primitive
    description := "Cosine and affine sine powers, with the real endpoint selected by the sign of the affine factor" }

noncomputable def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.heads : List HeadSemantics := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads

private theorem parameter_not_pole {x : ℝ} (h : (∀ k : ℤ, x ≠ k) ∨ 0 < x) : ¬ IsNonpositiveInteger x := by
  rintro ⟨n, hn⟩
  cases h with
  | inl h => exact h (-(n:ℤ)) (by simpa using hn)
  | inr h => linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem nonpole_parameter_ne_zero {x : ℝ} (h : ¬ IsNonpositiveInteger x) : x ≠ 0 :=
  fun h₀ => h ⟨0, by simp [h₀]⟩

/-- Both endpoint charts: the cosine and affine signs are constant near every admissible point. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint_holds_real : rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.heads .real := by
  let R := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint
  refine ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have H := AppellF1DerivativeLaws.real (l := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.heads) (by simp [R, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.heads, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads]) hE
  have hF (a b₁ b₂ c x y : ℝ) : E.head ⟨"rubi1", "AppellF1"⟩ [a,b₁,b₂,c,x,y] = realAppellF1 a b₁ b₂ x y := H.head a b₁ b₂ c x y
  have hD (a b₁ b₂ c x y : ℝ) : E.headDefined ⟨"rubi1", "AppellF1"⟩ [a,b₁,b₂,c,x,y] ↔ AppellF1Domain (· < 1) a b₁ b₂ c x y := H.dom a b₁ b₂ c x y
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hbody => ?_
  simp only [R, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, primitive, phase, sine, cosine, endpoint, cosineSign, sign,
    width, anchorVal, firstParameter, q, affine, over, plus, times, inv, CosinePowerEndpointExpr.abs, minus, neg] at hc hbody ⊢
  read_real at hc hbody ⊢
  simp only [hF, hD, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_two_real,
    intValue?_neg_one_real, Real.rpow_neg_one, realWithHeads_pow_eq, ← sub_eq_add_neg, neg_one_mul,
    Real.rpow_two, ← div_eq_mul_inv] at hc hbody ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at hc hbody ⊢
  obtain ⟨hB,_,⟨i,hi⟩,_,_,_,hf,_,_,hb⟩ := hc
  have hpole := parameter_not_pole (x := (p+1)/2) (hB.imp (fun h k hk => h ⟨k,hk⟩) id)
  subst m
  have K := PowerDerivativeLaws.real
  have hd := hasDerivAt_affine_sine_endpoint (m := i) hf hb
    (K.ne_zero _ _ hbody.self_of_nhds.2) hbody.self_of_nhds.1 hpole
  refine ⟨_,_,hd,rfl,?_⟩
  filter_upwards [hbody] with v hV
  let c := Real.cos (e+f*v)
  let s := Real.sin (e+f*v)
  let j := quotientSign c
  let d := quotientSign (b*(a+b*s))
  let A := a+d*b
  let w := 1-d*s
  have hc₀ := right_ne_zero_of_mul (K.ne_zero _ _ hV.1)
  have hX := K.ne_zero _ _ hV.2
  have hs : |s| < 1 := by
    have h : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
    nlinarith [sq_pos_of_ne_zero hc₀, sq_abs s, abs_nonneg s]
  have ⟨hw, hw', hratio⟩ := affine_sine_endpoint_ratio hb hX hs
  have hA : A ≠ 0 := by intro h; have : 0 < (a+b*s)/A := hratio; simp [h] at this
  have hd₀ := quotientSign_sq (mul_ne_zero hb hX)
  have hy : d*b/A*w < 1 := by
    have e : 1-d*b/A*w = (a+b*s)/A := by
      field_simp [hA]; dsimp only [A,w]; linear_combination b*s*hd₀
    linarith
  have hjc : j*|c| = c := div_mul_cancel₀ _ (abs_ne_zero.mpr hc₀)
  have hG : PowerExtension.real.powDefined (g*j) p := by
    rcases hV.1 with h | ⟨hn,hm⟩
    · exact .inl (pos_of_mul_pos_left (show 0 < (g*j)*|c| by rwa [mul_assoc,hjc]) (abs_nonneg _))
    · exact .inr ⟨by intro h; apply hn; change g*c = 0; rw [← hjc, ← mul_assoc,h,zero_mul],hm⟩
  refine ⟨?_,by simp only [hF, one_div, quotientSign]⟩
  simp only [Option.some.injEq, exists_eq_left, exists_eq_left', Int.reduceLT, true_implies,
    and_true, true_or, ← show w = 1-d*s by rfl, ← show A = a+d*b by rfl,
    AppellF1Domain]
  repeat' first
    | exact True.intro
    | exact (by norm_num : (0:ℝ) < 2)
    | exact hf
    | exact abs_ne_zero.mpr hc₀
    | exact abs_ne_zero.mpr (mul_ne_zero hb hX)
    | exact hA
    | exact hG
    | exact K.int_defined _ i hA
    | exact nonpole_parameter_ne_zero hpole
    | exact hpole
    | exact hy
    | exact hw
    | exact (show (2:ℝ)⁻¹*w < 1 by rw [← one_div]; change 0 < 1+d*s at hw'; dsimp only [w]; linarith)
    | apply And.intro
    | apply Or.inl

private def sinePowerSample (s : String) : ℝ :=
  if s = "a" then 3 else if s = "m" then -1 else if s = "p" then 1/2 else if s = "e" then 0 else 1

private theorem sample_half_not_int (k : ℤ) : (1/2 : ℝ) ≠ k := by
  intro h
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have hk' : 1 ≤ k := by omega
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    linarith

private theorem sine_power_sample_conditions (E : HeadInterpretation ℝ) :
    ∀ c ∈ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) sinePowerSample c := by
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm]
  read_rule
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realWithHeads_pow_eq, sinePowerSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    Real.rpow_two, sample_half_not_int]
  intro k hk
  exact sample_half_not_int k ((intValue?_eq_some_iff _ _).mp hk)

private theorem sine_power_sample_body (E : HeadInterpretation ℝ) :
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update sinePowerSample "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.body := by
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm]
  read_real
  simp only [sinePowerSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    String.reduceEq, ite_true, ite_false, zero_add, one_mul]
  have h₁ : ∀ᶠ v : ℝ in 𝓝 0, 0 < Real.cos v :=
    continuousAt_const.eventually_lt (Real.continuous_cos.continuousAt (x := 0)) (by norm_num)
  have h₂ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 3 + Real.sin v :=
    Eventually.of_forall fun v => by linarith [Real.neg_one_le_sin v]
  exact h₁.and h₂ |>.mono fun _ h => ⟨.inl h.1,.inl h.2⟩

/-- The printed result is not real at the instance above: its first nonconstant power base
is `-1/3` with exponent `-1/4`, and its first Appell argument is `4/3`. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads .real := by
  intro ⟨hs,h⟩
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads hs
  have hR : AntiderivativeHoldsForAllExponents _ _ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.x rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.body rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.result := h E hE
  have bad := (hR sinePowerSample (sine_power_sample_conditions E) 0 (sine_power_sample_body E)).1.self_of_nhds
  simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm] at bad
  read_real at bad
  have hhead := hE Heads.appellF1 (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hd := (hhead _).2.mp bad.2.2
  norm_num [AppellF1Domain, sinePowerSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Real.rpow_neg_one, IsNonpositiveInteger] at hd
  obtain ⟨n,hn⟩ := hd.2
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint_applies_real (E : HeadInterpretation ℝ) :
    ∃ env : String → ℝ,
      (∀ c ∈ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c) ∧
      ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealEndpoint.body := by
  refine ⟨sinePowerSample, ?_, sine_power_sample_body E⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · right
    norm_num [firstParameter, over, plus, times, inv, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      sinePowerSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, Real.rpow_neg_one]
  · exact sine_power_sample_conditions E c hc

end OSR.Rubi
