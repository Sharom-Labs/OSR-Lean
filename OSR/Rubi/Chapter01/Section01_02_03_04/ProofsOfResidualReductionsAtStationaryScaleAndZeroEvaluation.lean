module

public import OSR.Rubi.Chapter01.Section01_02_03_04.RefutationsOfFourWrittenResidualConstantRules
public import OSR.Rubi.Stated.Common
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Regular replacements for two failures of the residual reductions

At `e=0`, factor out `d^q`. At `e≠0` and `Q(-d/e)=0`, divide
`Q(u)=a+bu+cu²` by the linear factor `d+eu`: raise `q` by one
and lower `p` by one, leaving the linear cofactor as a multiplier.
Neither variant chooses a branch for a new power of the cofactor.
-/

namespace OSR.Rubi.ResidualReductionsAtStationaryScaleAndZeroEvaluation

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Rubi.FourWrittenResidualConstantRules

abbrev i (e : Expr) := Expr.pow e (z (-1))
abbrev sq (e : Expr) := Expr.pow e (z 2)
abbrev xpow := Expr.pow (v "x") (v "m")
abbrev u := Expr.pow (v "x") (v "n")
abbrev bin := s (v "d") (m (v "e") u)
abbrev quad (tri : Bool) := s (if tri then s (v "a") (m (v "b") u) else v "a") (m (v "c") (Expr.pow (v "x") (v "n2")))
abbrev b (tri : Bool) := if tri then v "b" else z 0
abbrev sub (x y : Expr) := s x (m (z (-1)) y)
abbrev evaluation (tri : Bool) := s (sub (m (v "c") (sq (v "d"))) (m (m (b tri) (v "d")) (v "e"))) (m (v "a") (sq (v "e")))
abbrev cofactor (tri : Bool) := s (m (m (v "c") u) (i (v "e")))
  (m (sub (m (b tri) (v "e")) (m (v "c") (v "d"))) (i (sq (v "e"))))
abbrev weight := Expr.pow (v "d") (v "q")

def stationary (neg tri : Bool) : CalculusRule := {asPrinted neg tri with
  id := (translated neg tri).id ++ "AtStationaryBinomial", conditions := [.eq (v "e") (z 0)],
  result := m weight (v "I1"), integrals := [("I1", m xpow (Expr.pow (quad tri) (v "p")))] }

def zeroEvaluation (neg tri : Bool) : CalculusRule := {asPrinted neg tri with
  id := (translated neg tri).id ++ "AtZeroEvaluation", conditions := [twice, .ne (v "e") (z 0), .eq (evaluation tri) (z 0)],
  result := v "I1", integrals := [("I1", m (m (m xpow (Expr.pow bin (s (v "q") (z 1))))
    (Expr.pow (quad tri) (s (v "p") (z (-1))))) (cofactor tri))] }

private theorem factor {K : Type*} [Field K] {a b c d e u : K} (he : e ≠ 0)
    (hz : c*d^2-b*d*e+a*e^2=0) :
    (d+e*u)*(c*u/e+(b*e-c*d)/e^2) = a+b*u+c*u^2 := by
  field_simp [he]
  linear_combination -hz

local macro "read_residual_chart" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  simp only [stationary, zeroEvaluation, asPrinted, translated, r15, r16, r17, r18, twice, xpow, u,
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction,
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction,
    bin, quad, b, sub, evaluation, cofactor, i, sq, weight, v, z, m, s, ite_false, ite_true] $[$loc]?
  read_rule $[$loc]?
  try simp only [zpow_neg_one, zpow_one, one_mul, mul_one, zero_mul, add_zero, neg_one_mul,
    ← sub_eq_add_neg] $[$loc]?))

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}

private theorem stationary_of_laws (L : InterpretationLaws I P) (neg tri : Bool) :
    (stationary neg tri).HoldsForIntegrandWithPowers I P (stationary neg tri).body := by
  cases neg <;> cases tri <;> refine L.one_integral_reduction_holds fun env hc t hF => ?_
  all_goals
    have ht := hF.self_of_nhds
    read_residual_chart at hc ht ⊢
    have he : env "e" = 0 := hc
    simp only [he, zero_mul, add_zero] at ht ⊢
    let k := P.pow (env "d") (env "q")
    refine ⟨fun _ => 0, fun _ => k, 0, ?_, hasDerivAt_const _ _, hasDerivAt_const _ _,
      ⟨ht.1.1, ht.2⟩, ?_, ?_⟩
    · intro w value
      simp [k]
    · exact ht.1.2.2
    · simp [k, mul_left_comm, mul_assoc]

private theorem zero_evaluation_of_laws (L : InterpretationLaws I P) (neg tri : Bool) :
    (zeroEvaluation neg tri).HoldsForIntegrandWithPowers I P (zeroEvaluation neg tri).body := by
  cases neg <;> cases tri <;> refine L.one_integral_reduction_holds fun env hc t hF => ?_
  all_goals
    have ht := hF.self_of_nhds
    read_residual_chart at hc ht ⊢
    obtain ⟨hn, he, hz⟩ := hc
    rw [hn] at ht ⊢
    obtain ⟨⟨hm, hn', hq⟩, hn2, hp⟩ := ht
    let U := P.pow t (env "n")
    have hsq := L.shift (v := t) (e := 2*env "n") (r := U^2) 2 0 hn' rfl
      (by push_cast; ring) (by simp [U])
    rw [hsq.2] at hp ⊢
    have hq' := L.shift (v := env "d"+env "e"*U) (e := env "q"+1)
      (r := P.pow (env "d"+env "e"*U) (env "q")*(env "d"+env "e"*U)) 1 1 hq rfl
      (by push_cast; ring) (by simp [U])
    have lower {A : K} (hA : P.powDefined A (env "p")) :=
      L.shift (v := A) (e := env "p" - 1) (r := P.pow A (env "p") * A⁻¹) 1 (-1) hA rfl
        (by push_cast; ring) (by simp [zpow_neg_one])
    have hp' := lower hp
    have hQnz := L.pow.ne_zero _ _ hp
    have hftri {b0 : K} (hb : env "c"*(env "d")^2-b0*env "d"*env "e"+env "a"*(env "e")^2=0) :=
      factor (u := U) he hb
    refine ⟨fun _ => 0, fun _ => 1, 0, ?_, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
    · intro w value
      simp
    · simp [hm, hn', hn2, hq'.1, hp'.1, he, pow_ne_zero 2 he, hsq.1, U]
    · rw [show P.pow (env "d"+env "e"*P.pow t (env "n")) (env "q"+1) = _ from hq'.2, hp'.2]
      simp only [zero_add, one_mul]
      generalize P.pow t (env "m") = A
      generalize P.pow (env "d"+env "e"*U) (env "q") = G
      first
      | let Q := env "a"+env "b"*U+env "c"*U^2
        let S := env "c"*U*(env "e")⁻¹+(env "b"*env "e"-env "c"*env "d")*((env "e")^2)⁻¹
        have hf : (env "d"+env "e"*U)*S = Q := by
          simpa [Q, S, div_eq_mul_inv] using hftri (b0 := env "b") hz
        calc
          _ = A*G*P.pow Q (env "p")*(((env "d"+env "e"*U)*S)*Q⁻¹) := by dsimp [Q, S, U]; ring
          _ = _ := by rw [hf, mul_inv_cancel₀ hQnz, mul_one]
      | let Q := env "a"+env "c"*U^2
        let S := env "c"*U*(env "e")⁻¹+(-(env "c"*env "d"))*((env "e")^2)⁻¹
        have hz' : env "c"*(env "d")^2-(0 : K)*env "d"*env "e"+env "a"*(env "e")^2=0 := by simpa using hz
        have hf : (env "d"+env "e"*U)*S = Q := by
          simpa [Q, S, div_eq_mul_inv] using hftri (b0 := 0) hz'
        calc
          _ = A*G*P.pow Q (env "p")*(((env "d"+env "e"*U)*S)*Q⁻¹) := by dsimp [Q, S, U]; ring
          _ = _ := by rw [hf, mul_inv_cancel₀ hQnz, mul_one]

theorem stationary_holds_real (neg tri : Bool) : (stationary neg tri).HoldsForAllExponents .real :=
  stationary_of_laws InterpretationLaws.real neg tri

theorem stationary_holds_complex (neg tri : Bool) : (stationary neg tri).HoldsForAllExponents .complex :=
  .of_off_all_cuts (by cases neg <;> cases tri <;> decide) (stationary_of_laws InterpretationLaws.complex neg tri)

theorem zeroEvaluation_holds_real (neg tri : Bool) : (zeroEvaluation neg tri).HoldsForAllExponents .real :=
  zero_evaluation_of_laws InterpretationLaws.real neg tri

theorem zeroEvaluation_holds_complex (neg tri : Bool) : (zeroEvaluation neg tri).HoldsForAllExponents .complex :=
  .of_off_all_cuts (by cases neg <;> cases tri <;> decide) (zero_evaluation_of_laws InterpretationLaws.complex neg tri)

end OSR.Rubi.ResidualReductionsAtStationaryScaleAndZeroEvaluation

namespace OSR.Rubi

open OSR.Calculus ResidualReductionsAtStationaryScaleAndZeroEvaluation

/-- On the zero-scale chart, extract the constant binomial power without dividing by its scale. -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial : CalculusRule :=
  {stationary false true with
    conditions := (stationary false true).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:15"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#15" }

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial_holds_real :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_holds_real false true

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial_holds_complex :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial.HoldsForAllExponents .complex :=
  stationary_holds_complex false true

/-- On the zero-evaluation chart with nonzero scale, transfer one power using the linear cofactor. -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation : CalculusRule :=
  {zeroEvaluation false true with
    conditions := (zeroEvaluation false true).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:15"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#15" }

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation_holds_real :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation.HoldsForAllExponents .real :=
  zeroEvaluation_holds_real false true

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation_holds_complex :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation.HoldsForAllExponents .complex :=
  zeroEvaluation_holds_complex false true

/-- On the zero-scale chart, extract the constant binomial power without dividing by its scale. -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial : CalculusRule :=
  {stationary false false with
    conditions := (stationary false false).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:16"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#16" }

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial_holds_real :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_holds_real false false

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial_holds_complex :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial.HoldsForAllExponents .complex :=
  stationary_holds_complex false false

/-- On the zero-evaluation chart with nonzero scale, transfer one power using the linear cofactor. -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation : CalculusRule :=
  {zeroEvaluation false false with
    conditions := (zeroEvaluation false false).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:16"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#16" }

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation_holds_real :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation.HoldsForAllExponents .real :=
  zeroEvaluation_holds_real false false

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation_holds_complex :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation.HoldsForAllExponents .complex :=
  zeroEvaluation_holds_complex false false

/-- On the zero-scale chart, extract the constant binomial power without dividing by its scale. -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial : CalculusRule :=
  {stationary true true with
    conditions := (stationary true true).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:17"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#17" }

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial_holds_real :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_holds_real true true

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial_holds_complex :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomial.HoldsForAllExponents .complex :=
  stationary_holds_complex true true

/-- On the zero-evaluation chart with nonzero scale, transfer one power using the linear cofactor. -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation : CalculusRule :=
  {zeroEvaluation true true with
    conditions := (zeroEvaluation true true).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:17"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#17" }

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation_holds_real :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation.HoldsForAllExponents .real :=
  zeroEvaluation_holds_real true true

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation_holds_complex :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtZeroEvaluation.HoldsForAllExponents .complex :=
  zeroEvaluation_holds_complex true true

/-- On the zero-scale chart, extract the constant binomial power without dividing by its scale. -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial : CalculusRule :=
  {stationary true false with
    conditions := (stationary true false).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:18"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#18" }

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial_holds_real :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary_holds_real true false

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial_holds_complex :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomial.HoldsForAllExponents .complex :=
  stationary_holds_complex true false

/-- On the zero-evaluation chart with nonzero scale, transfer one power using the linear cofactor. -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation : CalculusRule :=
  {zeroEvaluation true false with
    conditions := (zeroEvaluation true false).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:18"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#18" }

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation_holds_real :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation.HoldsForAllExponents .real :=
  zeroEvaluation_holds_real true false

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation_holds_complex :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtZeroEvaluation.HoldsForAllExponents .complex :=
  zeroEvaluation_holds_complex true false

end OSR.Rubi
