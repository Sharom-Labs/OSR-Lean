module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsCosinePowerRealEndpoint
import OSR.Toolkit.AffineSinePoleAppell
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.PolynomialSums
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology
open CosinePowerEndpointExpr (plus times minus neg over inv affine width endpoint anchorVal phase sine cosine firstParameter q)

namespace CosinePowerPoleExpr

def reciprocalWidth : Expr := inv width
def lowerBound : Expr := over (times endpoint (.var "b")) anchorVal
def center : Expr := plus (.int 1) (.app1 .abs lowerBound)
def w : Expr := minus reciprocalWidth center
def firstScale : Expr := minus (times (.int 2) center) (.int 1)
def secondScale : Expr := minus center lowerBound
def degree : Expr := minus (neg (plus (.var "p") (.var "m"))) (.int 1)
def moment : Expr :=
  let j := Expr.var "j"
  let A := plus j (.int 1)
  let F := Expr.head ⟨"rubi1", "AppellF1"⟩ (.args [A, neg q, neg (.var "m"), plus A (.int 1),
    times (neg (over (.int 2) firstScale)) w, times (neg (over (.int 1) secondScale)) w])
  let coeff := Expr.head ⟨"combinat1", "binomial"⟩ (.args [degree, j])
  times (times coeff (.pow center (minus degree j))) (times (over (.pow w A) A) F)
def moments : Expr := .bind ⟨"arith1", "sum"⟩ "j" (.args [moment]) (.args [.int 0, degree])
def primitive : Expr :=
  times (over (times (times endpoint (.pow (.var "g") (.var "p"))) (.pow anchorVal (.var "m"))) (.var "f"))
    (times (times (.pow firstScale q) (.pow secondScale (.var "m"))) moments)

end CosinePowerPoleExpr

open CosinePowerPoleExpr

/-- Odd negative cosine powers, where the unshifted endpoint Appell parameter is a pole. -/
def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative : CalculusRule :=
  { rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm with
    id := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.id ++ "RealOddNegative"
    conditions := [.int firstParameter, .ge (.int 0) firstParameter] ++ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm.conditions
    result := primitive
    description := "Odd negative cosine powers, using a finite sum of Appell moments" }

noncomputable def rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads : List HeadSemantics := [appellF1, binomial, finiteSum]

private theorem neg_nat_succ_of_int {i : ℤ} (h : (i:ℝ) < 0) :
    ∃ k : ℕ, (i:ℝ) = ((-(k+1:ℕ):ℤ):ℝ) := by
  have hi : i < 0 := by exact_mod_cast h
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i-1 by omega)
  exact ⟨k, by exact_mod_cast (show i = -((k+1:ℕ):ℤ) by omega)⟩

private theorem odd_negative_of_int {p : ℝ} {i : ℤ} (hi : (p+1)/2 = i) (hn : (p+1)/2 ≤ 0) :
    ∃ n : ℕ, p = ((-(2*n+1:ℕ):ℤ):ℝ) := by
  have h : i ≤ 0 := by rw [hi] at hn; exact_mod_cast hn
  obtain ⟨n,he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
  have hr : -(i:ℝ) = n := by exact_mod_cast he
  exact ⟨n, by push_cast; linarith⟩

private theorem point_facts {a b s : ℝ} (hb : b ≠ 0) (hX : a+b*s ≠ 0) (hs : |s| < 1) :
    let d := quotientSign (b*(a+b*s))
    let A := a+d*b
    let lowerBound := d*b/A
    let W := 1-d*s
    A ≠ 0 ∧ 0 < W ∧ 1/2 < W⁻¹ ∧ lowerBound < W⁻¹ := by
  dsimp only
  let d := quotientSign (b*(a+b*s))
  let A := a+d*b
  let W := 1-d*s
  obtain ⟨hW,hW',hr⟩ := affine_sine_endpoint_ratio hb hX hs
  change 0 < W at hW
  change 0 < 1+d*s at hW'
  change 0 < (a+b*s)/A at hr
  have hA : A ≠ 0 := by intro h; simp [h] at hr
  have hd := quotientSign_sq (mul_ne_zero hb hX)
  change d^2=1 at hd
  refine ⟨hA,hW,?_,?_⟩
  · rw [← one_div]; apply (lt_div_iff₀ hW).2; dsimp only [W]; linarith
  · rw [← one_div]; apply (lt_div_iff₀ hW).2
    have e : 1-d*b/A*W = (a+b*s)/A := by
      field_simp [hA]; dsimp only [A,W]; linear_combination b*s*hd
    linarith

private theorem read_pole_moments (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads)
    (ρ : String → ℝ) (n k : ℕ)
    (hp : ρ "p" = ((-(2*n+1:ℕ):ℤ):ℝ)) (hm : ρ "m" = ((-(k+1:ℕ):ℤ):ℝ))
    (hb : ρ "b" ≠ 0) (hs : |Real.sin (ρ "e" + ρ "f" * ρ "x")| < 1)
    (hX : ρ "a"+ρ "b"*Real.sin (ρ "e" + ρ "f" * ρ "x") ≠ 0) :
    let s := Real.sin (ρ "e"+ρ "f"*ρ "x")
    let d := quotientSign (ρ "b"*(ρ "a"+ρ "b"*s))
    let l := d*ρ "b"/(ρ "a"+d*ρ "b")
    let u := (1-d*s)⁻¹
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ
        (times (times (.pow firstScale q) (.pow secondScale (.var "m"))) moments) ∧
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ
        (times (times (.pow firstScale q) (.pow secondScale (.var "m"))) moments) = affineSinePoleSum n k l u := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let K := PowerExtension.realWithHeads E
  let a := ρ "a"
  let b := ρ "b"
  let s := Real.sin (ρ "e"+ρ "f"*ρ "x")
  let d := quotientSign (b*(a+b*s))
  let A := a+d*b
  let l := d*b/A
  let u := (1-d*s)⁻¹
  let r := 1+|l|
  let P₀ := 2*r-1
  let Q₀ := r-l
  let w₀ := u-r
  let N₀ := 2*n+k+1
  have ⟨hA,hW,hu₁,hu₂⟩ := point_facts hb hX hs
  change A ≠ 0 at hA
  change 0 < 1-d*s at hW
  change 1/2 < u at hu₁
  change l < u at hu₂
  have hP : 0 < P₀ := by dsimp [P₀,r]; linarith [abs_nonneg l]
  have hQ : 0 < Q₀ := by dsimp [Q₀,r]; linarith [le_abs_self l]
  have hP' : 1 - -(2/P₀)*w₀ = (2*u-1)/P₀ := by dsimp only [w₀]; field_simp [hP.ne']; dsimp [P₀]; ring
  have hQ' : 1 - -(1/Q₀)*w₀ = (u-l)/Q₀ := by dsimp only [w₀]; field_simp [hQ.ne']; dsimp [Q₀]; ring
  have hcut₁ : -(2/P₀)*w₀ < 1 := by linarith [div_pos (show 0 < 2*u-1 by linarith) hP]
  have hcut₂ : -(1/Q₀)*w₀ < 1 := by linarith [div_pos (sub_pos.mpr hu₂) hQ]
  have hDen := abs_ne_zero.mpr (mul_ne_zero hb hX)
  have hS := hE finiteSum (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads]) _ rfl
  have hBin := hE binomial (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads]) _ rfl
  have H := AppellF1DerivativeLaws.real (l := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads) (by simp [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads]) hE
  let F : PartialFunction ℝ := ⟨fun j => eval I (Function.update ρ "j" j) moment,
    fun j => Defined I (Function.update ρ "j" j) moment⟩
  let coeff (j : ℕ) := (N₀.choose j : ℝ) * r^(N₀-j) * (w₀^(j+1)/(j+1) *
    realAppellF1 (j+1) (n+1) (k+1) (-(2/P₀)*w₀) (-(1/Q₀)*w₀))
  have hN : -(ρ "p"+ρ "m")-1 = (N₀:ℝ) := by rw [hp,hm]; dsimp only [N₀]; push_cast; ring
  have hq : (ρ "p"-1)/2 = ((-(n+1:ℕ):ℤ):ℝ) := by rw [hp]; push_cast; ring
  have key : ∀ j < N₀+1, F.dom (j:ℝ) ∧ F.val (j:ℝ) = coeff j := by
    intro j hj
    have hj' : j ≤ N₀ := Nat.lt_succ_iff.mp hj
    have hsub : (N₀:ℝ) - j = ((N₀-j:ℕ):ℝ) := (Nat.cast_sub hj').symm
    have hbD : E.headDefined binomial.sym [(N₀:ℝ),(j:ℝ)] := (hBin _).2.2 ⟨⟨N₀,rfl⟩,⟨j,rfl⟩⟩
    have hbV : E.head binomial.sym [(N₀:ℝ),(j:ℝ)] = (N₀.choose j:ℝ) := by
      refine (hBin _).1.trans ?_
      change ((Heads.natValue (N₀:ℝ)).choose (Heads.natValue (j:ℝ)):ℝ) = _
      rw [Heads.natValue_cast,Heads.natValue_cast]
    have hdF : E.headDefined ⟨"rubi1","AppellF1"⟩ [j+1,n+1,k+1,(j+1)+1,-(2/P₀)*w₀,-(1/Q₀)*w₀] :=
      (H.dom _ _ _ _ _ _).2 ⟨rfl, (by rintro ⟨v,hv⟩; linarith [Nat.cast_nonneg (α := ℝ) v, Nat.cast_nonneg (α := ℝ) j]), .inl hcut₁, .inl hcut₂⟩
    have hvF : E.head ⟨"rubi1","AppellF1"⟩ [j+1,n+1,k+1,(j+1)+1,-(2/P₀)*w₀,-(1/Q₀)*w₀] =
        realAppellF1 (j+1) (n+1) (k+1) (-(2/P₀)*w₀) (-(1/Q₀)*w₀) := H.head _ _ _ _ _ _
    simp only [F, coeff, moment, degree, w, reciprocalWidth, firstScale, secondScale, lowerBound, center, anchorVal, endpoint, affine, phase, sine,
      width, CosinePowerEndpointExpr.sign, CosinePowerEndpointExpr.abs, q, plus, minus, times, neg, over, inv]
    read_rule
    simp only [I, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_neg_one_real,
      intValue?_two_real, Option.some.injEq, exists_eq_left, exists_eq_left', Int.reduceLT, true_implies,
      zpow_neg, zpow_one, neg_one_mul, ← sub_eq_add_neg, ← div_eq_mul_inv, withHeadInterpretation_abs,
      withHeadInterpretation_abs_defined, true_and, and_true]
    simp only [hN, hq, hsub]
    simp only [hm, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one, neg_neg]
    have hjCast (j : ℕ) : intValue? (j:ℝ) = some (j:ℤ) :=
      (intValue?_eq_some_iff _ _).2 (by push_cast; rfl)
    have hjNext : intValue? ((j:ℝ)+1) = some ((j+1:ℕ):ℤ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hjCast (j+1)
    have hj₁ : (j:ℝ)+1 ≠ 0 := by positivity
    simp only [hjNext, hjCast, Option.some.injEq, exists_eq_left, exists_eq_left', Int.natCast_nonneg,
      not_lt_of_ge, forall_const, implies_true, and_true, zpow_natCast, Nat.cast_add, Nat.cast_one,
      Int.cast_add, Int.cast_one, Int.cast_natCast, false_implies, show ¬ ((j:ℤ)+1 < 0) by omega]
    refine ⟨?_,?_⟩
    · repeat' first
        | exact hbD
        | exact hA
        | exact hDen
        | exact hW.ne'
        | exact hP.ne'
        | exact hQ.ne'
        | exact hj₁
        | exact hdF
        | apply And.intro
    · simp only [show ((j:ℤ)+1) = ((j+1:ℕ):ℤ) by push_cast; rfl, zpow_natCast]
      change E.head ⟨"combinat1","binomial"⟩ [N₀,j] = _ at hbV
      change E.head ⟨"combinat1","binomial"⟩ [N₀,j] * r^(N₀-j) *
        (w₀^(j+1) / (j+1) * E.head ⟨"rubi1","AppellF1"⟩
          [j+1,n+1,k+1,j+1+1,-(2/P₀)*w₀,-(1/Q₀)*w₀]) = coeff j
      rw [hbV,hvF]
  have hsum := finiteSum_head_eq_sum_range hS (f := F) (b := (N₀:ℝ)) (N₀+1) (by push_cast; ring) coeff key
  simp only [moments, degree, reciprocalWidth, firstScale, secondScale, lowerBound, center, anchorVal, endpoint, affine, phase, sine,
    width, CosinePowerEndpointExpr.sign, CosinePowerEndpointExpr.abs, q, plus, minus, times, neg, over, inv]
  read_real
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_neg_one_real,
    intValue?_two_real, Option.some.injEq, exists_eq_left, exists_eq_left', Int.reduceLT, true_implies,
    Real.rpow_neg_one, neg_one_mul, ← sub_eq_add_neg, ← div_eq_mul_inv, true_and, and_true]
  simp only [hN,hq]
  simp only [hm]
  refine ⟨?_,?_⟩
  · repeat' first
      | exact True.intro
      | exact hA
      | exact hDen
      | exact hP
      | exact hQ
      | exact hsum.1
      | exact ⟨((0:ℕ):ℝ),(key 0 (Nat.zero_lt_succ N₀)).1⟩
      | apply And.intro
      | apply Or.inl
  · change P₀ ^ ((-(n+1:ℕ):ℤ):ℝ) * Q₀ ^ ((-(k+1:ℕ):ℤ):ℝ) *
      E.bind finiteSum.sym [F.val] [0,N₀] = affineSinePoleSum n k l u
    rw [hsum.2]
    rfl

private theorem read_pole_result (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads)
    (ρ : String → ℝ) (n k : ℕ)
    (hp : ρ "p" = ((-(2*n+1:ℕ):ℤ):ℝ)) (hm : ρ "m" = ((-(k+1:ℕ):ℤ):ℝ))
    (hb : ρ "b" ≠ 0) (hf : ρ "f" ≠ 0) (hg : ρ "g" ≠ 0) (hc : Real.cos (ρ "e"+ρ "f"*ρ "x") ≠ 0)
    (hX : ρ "a"+ρ "b"*Real.sin (ρ "e"+ρ "f"*ρ "x") ≠ 0) :
    let s := Real.sin (ρ "e"+ρ "f"*ρ "x")
    let d := quotientSign (ρ "b"*(ρ "a"+ρ "b"*s))
    let A := ρ "a"+d*ρ "b"
    let l := d*ρ "b"/A
    let u := (1-d*s)⁻¹
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ primitive ∧
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ primitive =
      (d * (ρ "g")^(ρ "p") * A^(ρ "m") / ρ "f") * affineSinePoleSum n k l u := by
  let s := Real.sin (ρ "e"+ρ "f"*ρ "x")
  let c := Real.cos (ρ "e"+ρ "f"*ρ "x")
  have hs : |s| < 1 := by
    have h : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
    nlinarith [sq_abs s, sq_pos_of_ne_zero hc, abs_nonneg s]
  have ⟨hd,hv⟩ := read_pole_moments E hE ρ n k hp hm hb hs hX
  have ⟨hA,_,_,_⟩ := point_facts hb hX hs
  have hDen := abs_ne_zero.mpr (mul_ne_zero hb hX)
  let scale := over (times (times endpoint (.pow (.var "g") (.var "p"))) (.pow anchorVal (.var "m"))) (.var "f")
  refine ⟨⟨?_,hd⟩,?_⟩
  · change DefinedWithPowers _ _ ρ scale
    simp only [scale, phase, sine, endpoint, CosinePowerEndpointExpr.sign, CosinePowerEndpointExpr.abs,
      affine, anchorVal, plus, times, over, inv]
    read_real
    simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_neg_one_real,
      Option.some.injEq, exists_eq_left, exists_eq_left', Int.reduceLT, true_implies, and_true, true_or,
      Real.rpow_neg_one, ← div_eq_mul_inv, hp, hm]
    repeat' first
      | exact hDen
      | exact hf
      | exact hA
      | exact hg
      | exact (show ∃ j : ℤ, (-1:ℝ) = j from ⟨-1,by norm_num⟩)
      | exact ⟨_,rfl⟩
      | apply And.intro
      | apply Or.inr
  · change evalWithPowers _ _ ρ scale * evalWithPowers _ _ ρ
        (times (times (.pow firstScale q) (.pow secondScale (.var "m"))) moments) = _
    rw [hv]
    simp only [scale, phase, sine, endpoint, CosinePowerEndpointExpr.sign, CosinePowerEndpointExpr.abs,
      affine, anchorVal, plus, times, over, inv]
    read_real
    simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.rpow_neg_one,
      ← div_eq_mul_inv, quotientSign]

/-- Covers the whole real domain left out by the nonresonant endpoint charts. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative_holds_real : rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads .real := by
  let R := rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative
  refine ⟨by simp [R, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.heads, AllHeadsHaveMeaning, Heads.appellF1, Heads.binomial, Heads.finiteSum], fun E hE => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hbody => ?_
  simp only [R, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, List.cons_append, List.nil_append, firstParameter, plus, times, over, inv] at hc hbody ⊢
  read_real at hc hbody ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_neg_one_real,
    Real.rpow_neg_one, ← div_eq_mul_inv, ← sub_eq_add_neg, neg_one_mul, Real.rpow_two] at hc hbody ⊢
  obtain ⟨⟨i,hi⟩,hLe,_,⟨m,hm⟩,hm',_,hg,hf,_,_,hb⟩ := hc
  obtain ⟨n,hn⟩ := odd_negative_of_int hi (by rcases hLe with h | h <;> linarith)
  obtain ⟨k,hk⟩ := neg_nat_succ_of_int (hm ▸ hm')
  have hk' := hm.trans hk
  have K := PowerDerivativeLaws.real
  have hC₀ := right_ne_zero_of_mul (K.ne_zero _ _ hbody.self_of_nhds.1)
  have hX₀ := K.ne_zero _ _ hbody.self_of_nhds.2
  have H := hasDerivAt_affine_sine_odd_negative (g := env "g") (n := n) (k := k) hf hb hC₀ hX₀
  refine ⟨_,_,H,by rw [hn,hk'],?_⟩
  filter_upwards [hbody] with v hv
  have hr := read_pole_result E hE (Function.update env "x" v) n k (by simpa using hn) (by simpa using hk')
    (by simpa using hb) (by simpa using hf) (by simpa using hg)
    (by simpa using right_ne_zero_of_mul (K.ne_zero _ _ hv.1))
    (by simpa using K.ne_zero _ _ hv.2)
  have hread := (InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff
    (Function.update env "x" v) primitive
  refine ⟨hread.2.mp hr.1,hread.1.symm.trans ?_⟩
  simpa only [Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, hn,hk'] using hr.2

private def poleSample (s : String) : ℝ :=
  if s = "a" then 3 else if s = "m" ∨ s = "p" then -1 else if s = "e" then 0 else 1

/-- `p = m = -1`, `a = 3`, `e = 0`, `b = f = g = 1` is admissible near zero. -/
theorem rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative_applies_real (E : HeadInterpretation ℝ) :
    ∃ env : String → ℝ,
      (∀ c ∈ rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c) ∧
      ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative.body := by
  refine ⟨poleSample,?_,?_⟩
  · simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm, firstParameter, plus, times, over, inv,
      List.cons_append, List.nil_append]
    read_rule
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realWithHeads_pow_eq, poleSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.rpow_two,
      Real.rpow_neg_one, intValue?_eq_some_iff]
  · simp only [rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormRealOddNegative, rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm]
    read_real
    simp only [poleSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      String.reduceEq, ite_true, ite_false, false_or, or_true, zero_add, one_mul]
    have h₁ : ∀ᶠ v : ℝ in 𝓝 0, 0 < Real.cos v :=
      continuousAt_const.eventually_lt (Real.continuous_cos.continuousAt (x := 0)) (by norm_num)
    have h₂ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 3 + Real.sin v :=
      Eventually.of_forall fun v => by linarith [Real.neg_one_le_sin v]
    exact (h₁.and h₂).mono fun _ h => ⟨.inl h.1,.inl h.2⟩

end OSR.Rubi
