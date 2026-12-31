module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-!
# Real half-root substitutions without a fixed linear normalization

Both printed residuals divide a positive linear radicand by `d+c*s`, where
`s = √(-b/a)`. The half-root coordinate itself does not require this
normalization. Keep the actual linear radicand after changing coordinates.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace HalfRootLinearScale
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev squareExpr (e : Expr) := Expr.pow e (.int 2)
abbrev root (e : Expr) := Expr.app2 .root e (.int 2)
abbrev nz (s : String) := Condition.ne (v s) (.int 0)
abbrev fundamental : List Condition :=
  [.gt (.int 0) (mul (v "b") (inv (v "a"))), .gt (v "a") (.int 0)]
abbrev asPrinted (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "AsPrinted", offCutComplex := [], conditions := fundamental }

abbrev s : Expr := root (mul (mul (.int (-1)) (v "b")) (inv (v "a")))
abbrev linearInHalfRoot : Expr := add (v "c")
  (mul (mul (v "d") (inv s)) (add (.int 1) (mul (.int (-2)) (squareExpr (v "x")))))
abbrev otherRoot : Expr := root (add (.int 1) (mul (.int (-1)) (squareExpr (v "x"))))
abbrev actualLinearRule (r : CalculusRule) (residual : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "WithActualLinearRadicand"
    offCutComplex := []
    conditions := fundamental
    result := mul (mul (.int (-2)) (inv (mul (root (v "a")) s))) (v "I1")
    integrals := [("I1", residual)]
    description := "Half-root substitution retaining the linear radicand" }

def sample : String → ℝ := fun k =>
  if k = "b" then -1 else if k = "c" then 2 else if k = "d" then -3 else 1

theorem source_positive : ∀ᶠ x in 𝓝 (1/2 : ℝ), 0 < 2 + -3*x ∧ 0 < 1 + -(x^2) :=
  ((show ContinuousAt (fun x : ℝ => 2 + -3*x) (1/2) by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 1 + -(x^2)) (1/2) by fun_prop).eventually (lt_mem_nhds (by norm_num)))

theorem sqrt_quarter : Real.sqrt (1/4 : ℝ) = 1/2 := by
  rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Where the source linear base is positive, the original residual's
nonzero square root exists exactly for a positive normalizing divisor. -/
theorem written_linear_scale_iff {s L D : ℝ} (hs : 0 < s) (hL : 0 < L) :
    D ≠ 0 ∧ 0 < s * L / D ↔ 0 < D := by
  constructor
  · rintro ⟨hD0, h⟩
    by_contra! hD
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (mul_pos hs hL).le hD)) h
  · intro hD
    exact ⟨hD.ne', div_pos (mul_pos hs hL) hD⟩

theorem half_root_chart {a b s x : ℝ} (ha : 0 < a) (hs : a*s^2 = -b)
    (hQ : 0 < a+b*x^2) :
    let u := (1 + -1*s*x)*2⁻¹
    0 < u ∧ 0 < 1-u ∧ √(a+b*x^2) = 2*√a*√u*√(1-u) := by
  dsimp only
  let u := (1 + -1*s*x)*2⁻¹
  have hu : a+b*x^2 = 4*a*u*(1-u) := by
    dsimp [u]
    linear_combination x^2 * hs
  have hup : 0 < u*(1-u) := by
    have h : 0 < (4*a)*(u*(1-u)) := by
      calc
        0 < a+b*x^2 := hQ
        _ = (4*a)*(u*(1-u)) := by rw [hu]; ring
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)) h
  have h0 : 0 < u := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (by linarith))) hup
  have h1 : 0 < 1-u := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h0.le hn)) hup
  refine ⟨h0, h1, ?_⟩
  rw [hu, Real.sqrt_mul (by positivity : 0 ≤ 4*a*u), Real.sqrt_mul (by positivity : 0 ≤ 4*a),
    Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

end HalfRootLinearScale

open HalfRootLinearScale

local notation "r59" => rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution
local notation "r62" => rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution

def rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution

def rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- `x=1/2` maps to `y=1/2`; the first printed residual radicand is `-1/2`. -/
theorem rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted.heads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted .real := by
  intro h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := asPrinted rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution) rfl sample (1/2)
    ?_ ?_ ((asPrinted rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution).integrals.head!) (by simp [asPrinted, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, List.head!]) ?_
    (h.2 E (by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted.heads]))
  · real_defined [asPrinted, fundamental, nz, mul, v, inv, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    filter_upwards [source_positive] with x hx
    have hL : 3*x ≤ 2 := by linarith [hx.1]
    have hQ : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2]
    real_defined [asPrinted, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, sample, E, Function.update, hx.1, hx.2, hL, hQ, root_eq, (show 3*x < 2 by linarith [hx.1]),
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2).ne']
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    real_defined [asPrinted, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, sample, E, Function.update, root_eq, List.head!, Real.sqrt_one, sqrt_quarter,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

def rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution

def rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- The same substitution fails for the reciprocal-root residual. -/
theorem rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted .real := by
  intro h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := asPrinted rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution) rfl sample (1/2)
    ?_ ?_ ((asPrinted rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution).integrals.head!) (by simp [asPrinted, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, List.head!]) ?_
    (h.2 E (by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads]))
  · real_defined [asPrinted, fundamental, nz, mul, v, inv, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    filter_upwards [source_positive] with x hx
    have hL : 3*x ≤ 2 := by linarith [hx.1]
    have hQ : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2]
    real_defined [asPrinted, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, sample, E, Function.update, hx.1, hx.2, hL, hQ, root_eq, (show 3*x < 2 by linarith [hx.1]),
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2).ne']
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    real_defined [asPrinted, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, sample, E, Function.update, root_eq, List.head!, Real.sqrt_one, sqrt_quarter,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

def rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand : CalculusRule :=
  actualLinearRule rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution (mul (root linearInHalfRoot) (inv otherRoot))

def rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand : CalculusRule :=
  actualLinearRule rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution (inv (mul (root linearInHalfRoot) otherRoot))

local notation "w59" => rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand
local notation "w62" => rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand

def rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand.heads rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand, actualLinearRule, fundamental, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, mul, add, inv, squareExpr, root, v, s,
    linearInHalfRoot, otherRoot] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨⟨_, hb⟩, ha⟩ := hc
  have ha' : 0 < a := ha
  have hkp : 0 < -1*b*a⁻¹ := by
    rw [neg_one_mul, neg_mul]
    exact neg_pos.mpr hb
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  simp only [rv, rd] at ⊢
  generalize hS : √(-1*b*a⁻¹) = k at ⊢
  have hk : 0 < k := hS ▸ Real.sqrt_pos.2 hkp
  have hbal : a*k^2 = -b := by rw [← hS, Real.sq_sqrt hkp.le]; field_simp
  let U := fun x : ℝ => (1 + -1*k*x)*2⁻¹
  have hQ := hF.mono fun x h => L.radicand_ne_zero_of_root_ne_zero ⟨h.2.1, h.2.2⟩
  have hChart := hQ.mono fun x h => half_root_chart ha' hbal (pos_of_rootDefined_real_of_ne_zero h.1 h.2)
  have hD : ∀ᶠ x in 𝓝 t, HasStrictDerivAt (fun x => √(U x)) ((-1*k*2⁻¹)*(2*√(U x))⁻¹) x := by
    have hh := L.eventually_hasStrictDerivAt_root_comp (u := U) (u' := fun _ => (-1*k*2⁻¹))
      (hChart.mono fun x h => ⟨by
        simpa [U] using (((hasStrictDerivAt_id x).const_mul (-1*k)).const_add 1).mul_const (2⁻¹),
        (rd _).2 h.1.le, h.1.ne'⟩)
    exact hh.mono fun _ h => by simpa only [rv] using h.2.2
  refine ⟨-2*(√a*k)⁻¹, fun x => (-1*k*2⁻¹)*(2*√(U x))⁻¹, ?_⟩
  filter_upwards [hF, hChart, hD] with x hx ⟨h0,h1,he⟩ hd
  have pL := (rd _).mp hx.1
  have hYa : √(U x) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hYb : √(1-U x) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hsa := (Real.sqrt_pos.2 ha').ne'
  have hlin : c+d*k⁻¹*(1 + -(2*U x)) = c+d*x := by
    change c+d*k⁻¹*(1 + -(2*((1 + -1*k*x)*2⁻¹))) = c+d*x
    field_simp [hk.ne']; ring
  have hU : 0 < U x := h0
  have hy2 : (√(U x))^2 = U x := Real.sq_sqrt hU.le
  change √(a+b*x^2) = 2*√a*√(U x)*√(1-U x) at he
  have hv : 1 + -1*U x = 1-U x := by ring
  change 0 < 1 - U x at h1
  simp only [show (1 + -1*k*x)*2⁻¹ = U x from rfl, hy2, hv]
  simp only [show (-2 : ℝ) * U x = -(2 * U x) by ring, hlin]
  have hu1 : U x ≤ 1 := sub_nonneg.mp h1.le
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, trivial⟩, ?_, ?_⟩
  · simp [ha'.le, ha'.ne', hb.le, hU.le]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne') (inv_ne_zero two_ne_zero))
      (inv_ne_zero (mul_ne_zero two_ne_zero hYa))
  · simp [hsa, ha'.le, ha'.ne', hk.ne', hb.le]
  · simp [pL, hb.le, ha'.ne', hk.ne', hYb, hu1]
  · simp only [rv] at *
    rw [he]
    field_simp [hsa, hk.ne', hYa, hYb]

def rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand.heads rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand, actualLinearRule, fundamental, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, mul, add, inv, squareExpr, root, v, s,
    linearInHalfRoot, otherRoot] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨⟨_, hb⟩, ha⟩ := hc
  have ha' : 0 < a := ha
  have hkp : 0 < -1*b*a⁻¹ := by
    rw [neg_one_mul, neg_mul]
    exact neg_pos.mpr hb
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  simp only [rv, rd] at ⊢
  generalize hS : √(-1*b*a⁻¹) = k at ⊢
  have hk : 0 < k := hS ▸ Real.sqrt_pos.2 hkp
  have hbal : a*k^2 = -b := by rw [← hS, Real.sq_sqrt hkp.le]; field_simp
  let U := fun x : ℝ => (1 + -1*k*x)*2⁻¹
  have hQ := hF.mono fun x h => L.radicand_ne_zero_of_root_ne_zero ⟨h.1.2, right_ne_zero_of_mul h.2⟩
  have hChart := hQ.mono fun x h => half_root_chart ha' hbal (pos_of_rootDefined_real_of_ne_zero h.1 h.2)
  have hD : ∀ᶠ x in 𝓝 t, HasStrictDerivAt (fun x => √(U x)) ((-1*k*2⁻¹)*(2*√(U x))⁻¹) x := by
    have hh := L.eventually_hasStrictDerivAt_root_comp (u := U) (u' := fun _ => (-1*k*2⁻¹))
      (hChart.mono fun x h => ⟨by
        simpa [U] using (((hasStrictDerivAt_id x).const_mul (-1*k)).const_add 1).mul_const (2⁻¹),
        (rd _).2 h.1.le, h.1.ne'⟩)
    exact hh.mono fun _ h => by simpa only [rv] using h.2.2
  refine ⟨-2*(√a*k)⁻¹, fun x => (-1*k*2⁻¹)*(2*√(U x))⁻¹, ?_⟩
  filter_upwards [hF, hChart, hD] with x hx ⟨h0,h1,he⟩ hd
  have pL := pos_of_rootDefined_real_of_ne_zero hx.1.1
    (L.radicand_ne_zero_of_root_ne_zero ⟨hx.1.1, left_ne_zero_of_mul hx.2⟩).2
  have hYa : √(U x) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hYb : √(1-U x) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hsa := (Real.sqrt_pos.2 ha').ne'
  have hlin : c+d*k⁻¹*(1 + -(2*U x)) = c+d*x := by
    change c+d*k⁻¹*(1 + -(2*((1 + -1*k*x)*2⁻¹))) = c+d*x
    field_simp [hk.ne']; ring
  have hU : 0 < U x := h0
  have hy2 : (√(U x))^2 = U x := Real.sq_sqrt hU.le
  change √(a+b*x^2) = 2*√a*√(U x)*√(1-U x) at he
  have hv : 1 + -1*U x = 1-U x := by ring
  change 0 < 1 - U x at h1
  simp only [show (1 + -1*k*x)*2⁻¹ = U x from rfl, hy2, hv]
  simp only [show (-2 : ℝ) * U x = -(2 * U x) by ring, hlin]
  have hu1 : U x ≤ 1 := sub_nonneg.mp h1.le
  refine ⟨⟨?_, hd, ?_⟩, ⟨?_, trivial⟩, ?_, ?_⟩
  · simp [ha'.le, ha'.ne', hb.le, hU.le]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne') (inv_ne_zero two_ne_zero))
      (inv_ne_zero (mul_ne_zero two_ne_zero hYa))
  · simp [hsa, ha'.le, ha'.ne', hk.ne', hb.le]
  · simp [pL.le, hb.le, ha'.ne', hk.ne', hu1, hYb, (Real.sqrt_pos.2 pL).ne']
  · simp only [rv] at *
    rw [he]
    field_simp [hsa, hk.ne', hYa, hYb, (Real.sqrt_pos.2 pL).ne']

/-- The actual affine radicand covers the full written range. -/
theorem rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted.heads [rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 1/2, by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.1 hr
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted, asPrinted, fundamental, mul, v, inv, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    filter_upwards [source_positive] with x hx
    have hL : 3*x < 2 := by linarith [hx.1]
    have hQ : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2]
    real_defined [CoverageReading.real, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionAsPrinted, asPrinted, rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitution, sample, E, Function.update, hx.1, hx.2, hL.le, hL, hQ, root_eq,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2).ne']
  · intro G _ env t h
    exact ⟨rubi01_01_02_07Rule059SqrtLinearOverSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand, List.mem_singleton_self _, h.1, h.2⟩

/-- The actual affine radicand covers the full written range. -/
theorem rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads [rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 1/2, by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.1 hr
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, asPrinted, fundamental, mul, v, inv, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    filter_upwards [source_positive] with x hx
    have hL : 3*x < 2 := by linarith [hx.1]
    have hQ : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2]
    real_defined [CoverageReading.real, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, asPrinted, rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution, sample, E, Function.update, hx.1, hx.2, hL.le, hL, hQ, root_eq,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2).ne']
  · intro G _ env t h
    exact ⟨rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitutionWithActualLinearRadicand, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
