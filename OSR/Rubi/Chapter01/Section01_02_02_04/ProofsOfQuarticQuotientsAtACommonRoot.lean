module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules073To084OfXPowerTimesQuarticPowerOverQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Quartic quotient expansions on the common-root chart

For `y=x²`, write `Q=a+b*y+c*y²` and `B=d+e*y`. At a common root
with `e≠0`, retain the monomial weight and write `Q^p/B` as `Q^(p-1)`
times the polynomial cofactor. No branch choice for that cofactor is needed.
If `e=0`, the source instead supplies the nonzero constant `d`.
-/

namespace OSR.Rubi.QuarticQuotientsAtACommonRoot

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev m := Expr.app2 .mul
abbrev s := Expr.app2 .add
abbrev pow := Expr.pow
abbrev i (a : Expr) := pow a (z (-1))
abbrev sq (a : Expr) := pow a (z 2)
abbrev b (tri : Bool) := if tri then v "b" else z 0
abbrev y := sq (v "x")
abbrev w := pow (m (v "f") (v "x")) (v "m")
abbrev q (tri : Bool) := s (if tri then s (v "a") (m (v "b") y) else v "a")
  (m (v "c") (pow (v "x") (z 4)))
abbrev sub (a b : Expr) := s a (m (z (-1)) b)
abbrev divisor (tri : Bool) := s (sub (m (v "c") (sq (v "d"))) (m (m (b tri) (v "d")) (v "e")))
  (m (v "a") (sq (v "e")))
abbrev cofactor (tri : Bool) := s (m (m (v "c") y) (i (v "e")))
  (m (sub (m (b tri) (v "e")) (m (v "c") (v "d"))) (i (sq (v "e"))))

abbrev r83 := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion
abbrev r84 := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
abbrev old60 := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
abbrev old62 := rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion

def atCommonRoot (r : CalculusRule) (tri : Bool) : CalculusRule :=
  {r with
    id := r.id ++ "AtCommonRoot"
    conditions := [.ne (v "e") (z 0), .eq (divisor tri) (z 0)], result := v "I1",
    integrals := [("I1", m (m w (pow (q tri) (sub (v "p") (z 1)))) (cofactor tri))] }

/-- If the denominator is stationary, use its constant inverse. -/
def atStationary (r : CalculusRule) (tri : Bool) : CalculusRule :=
  {r with
    id := r.id ++ "AtStationaryBinomial"
    conditions := [.eq (v "e") (z 0)]
    result := m (i (v "d")) (v "I1")
    integrals := [("I1", m w (pow (q tri) (v "p")))] }

local macro "read_common_root_chart" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  simp only [atCommonRoot, atStationary, r83, r84, old60, old62,
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    v, z, m, s, pow, i, sq, b, y, w, q, sub, divisor, cofactor, ite_false, ite_true] $[$loc]?
  read_rule $[$loc]?
  try simp only [zpow_neg_one, zpow_one, one_mul, mul_one, zero_mul, add_zero, neg_one_mul,
    ← sub_eq_add_neg] $[$loc]?))

private theorem factor {K : Type*} [Field K] {a b c d e x : K} (he : e ≠ 0)
    (hz : c*d^2-b*d*e+a*e^2=0) :
    (d+e*x^2)*(c*x^2*(e⁻¹)+(b*e-c*d)*(e^2)⁻¹) = a+b*x^2+c*x^4 := by
  field_simp [he]
  linear_combination -hz

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}

private theorem holds_of_laws (L : InterpretationLaws I P) (tri : Bool) :
    let r := atCommonRoot (if tri then r83 else r84) tri
    r.HoldsForIntegrandWithPowers I P r.body := by
  cases tri <;> refine L.one_integral_reduction_holds fun env hc t hF => ?_
  all_goals
    have ht := hF.self_of_nhds
    read_common_root_chart at hc ht ⊢
    obtain ⟨he, hz⟩ := hc
    obtain ⟨⟨hm, hp⟩, hb⟩ := ht
    have lower {Q : K} (hQ : P.powDefined Q (env "p")) :=
      L.shift (v := Q) (e := env "p" - 1) (r := P.pow Q (env "p") * Q⁻¹) 1 (-1) hQ rfl
        (by push_cast; ring) (by simp [zpow_neg_one])
    have hs := lower hp
    have hQ := L.pow.ne_zero _ _ hp
    have hB := hb
    refine ⟨fun _ => 0, fun _ => 1, 0, by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
      ⟨⟨hm, hs.1⟩, he, pow_ne_zero 2 he⟩, ?_⟩
    simp only [zero_add, one_mul, hs.2]
    have cancel {Q B C U W : K} (h : B * C = Q) (hQ : Q ≠ 0) (hB : B ≠ 0) :
        U * (W * Q⁻¹) * C = U * W * B⁻¹ := by
      rw [← div_eq_mul_inv (U * W) B]
      apply (eq_div_iff hB).2
      calc
        U * (W * Q⁻¹) * C * B = U * W * Q⁻¹ * (B * C) := by ring
        _ = U * W := by rw [h, mul_assoc (U * W), inv_mul_cancel₀ hQ, mul_one]
    first
    | exact cancel (factor (x := t) he hz) hQ hB
    | have h := factor (x := t) (b := 0) he (by simpa using hz)
      simp only [zero_mul, add_zero, zero_sub] at h
      simpa only [zero_sub] using cancel h hQ hB

private theorem stationary_of_laws (L : InterpretationLaws I P) (tri : Bool) :
    let r := atStationary (if tri then r83 else r84) tri
    r.HoldsForIntegrandWithPowers I P r.body := by
  cases tri <;> refine L.one_integral_reduction_holds fun env hc t hF => ?_
  all_goals
    have ht := hF.self_of_nhds
    read_common_root_chart at hc ht ⊢
    have he : env "e" = 0 := hc
    simp only [he, zero_mul, add_zero] at ht ⊢
    refine ⟨fun _ => 0, fun _ => (env "d")⁻¹, 0, by simp, hasDerivAt_const _ _,
      hasDerivAt_const _ _, ht.1, ht.2, ?_⟩
    simp [mul_comm]

end OSR.Rubi.QuarticQuotientsAtACommonRoot

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit QuarticQuotientsAtACommonRoot

/-- Cancel the shared root using the cofactor at nonzero quadratic slope. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtCommonRoot : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atCommonRoot rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion true

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_real :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .real :=
  holds_of_laws InterpretationLaws.real true

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_complex :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds_of_laws InterpretationLaws.complex true)

/-- Cancel the shared root using the cofactor at nonzero quadratic slope. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atCommonRoot rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion false

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_real :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .real :=
  holds_of_laws InterpretationLaws.real false

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_complex :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds_of_laws InterpretationLaws.complex false)

/-- Cancel the shared root using the cofactor at nonzero quadratic slope. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atCommonRoot rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion false

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_real :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .real :=
  holds_of_laws InterpretationLaws.real false

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_complex :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds_of_laws InterpretationLaws.complex false)

/-- Cancel the shared root using the cofactor at nonzero quadratic slope. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atCommonRoot rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion false

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_real :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .real :=
  holds_of_laws InterpretationLaws.real false

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot_holds_complex :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtCommonRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds_of_laws InterpretationLaws.complex false)

/-- Extract the constant inverse on the stationary-denominator chart. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atStationary rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion true

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_real :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_of_laws InterpretationLaws.real true

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_complex :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_of_laws InterpretationLaws.complex true)

/-- Extract the constant inverse on the stationary-denominator chart. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atStationary rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion false

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_real :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_of_laws InterpretationLaws.real false

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_complex :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_of_laws InterpretationLaws.complex false)

/-- Extract the constant inverse on the stationary-denominator chart. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atStationary rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion false

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_real :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_of_laws InterpretationLaws.real false

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_complex :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_of_laws InterpretationLaws.complex false)

/-- Extract the constant inverse on the stationary-denominator chart. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial : CalculusRule :=
  QuarticQuotientsAtACommonRoot.atStationary rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion false

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_real :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_of_laws InterpretationLaws.real false

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial_holds_complex :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtStationaryBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_of_laws InterpretationLaws.complex false)

end OSR.Rubi
