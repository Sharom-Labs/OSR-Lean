module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}

local notation "V" => Expr.var
local notation "E" => Expr.int
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixr:80 " ^ₑ " => Expr.pow
local notation "Uₑ" => (V "a" +ₑ V "b" *ₑ V "x")
local notation "Wₑ" => (V "c" +ₑ V "d" *ₑ V "x")

/-- Keep the two affine powers separate in both terms of the reduction. -/
def rubi01_01_01_02Rule018TwoLinearPowersReductionSeparatePowers : CalculusRule :=
  { rubi01_01_01_02Rule018TwoLinearPowersReduction with
    id := rubi01_01_01_02Rule018TwoLinearPowersReduction.id ++ "SeparatePowers"
    result := (Uₑ ^ₑ V "m") *ₑ (Wₑ ^ₑ V "m") *ₑ ((E 2 *ₑ V "d" *ₑ V "m") ^ₑ E (-1)) +ₑ V "a" *ₑ V "I1"
    integrals := [("I1", (Uₑ ^ₑ V "n") *ₑ (Wₑ ^ₑ V "n"))] }

local notation "rule18" => rubi01_01_01_02Rule018TwoLinearPowersReductionSeparatePowers

private theorem linear_powers_reduction [CharZero K] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rule18).conditions (rule18).body (rule18).result (rule18).integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule018TwoLinearPowersReductionSeparatePowers) rfl
    (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule018TwoLinearPowersReductionSeparatePowers,
    rubi01_01_01_02Rule018TwoLinearPowersReduction, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [IsDifferentiableTerm, and_true, neg_one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at hc hF ⊢
  obtain ⟨heq, hshift, hd, hm⟩ := hc
  obtain rfl : m = n + 1 := by linear_combination hshift
  obtain ⟨hU, hW⟩ := hF
  have hxU := L.pow.ne_zero _ _ hU
  have hu := L.shift (e := n) (r := P.pow (a + b * x) (n + 1) * (a + b * x)⁻¹) 1 (-1) hU rfl
    (by push_cast; ring) (by simp)
  have hw := L.shift (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x)) 1 1 hW rfl
    (by push_cast; ring) (by simp)
  have hu' := L.shift (e := n + 1 + -1) (r := P.pow (a + b * x) (n + 1) * (a + b * x)⁻¹) 1 (-1) hU rfl
    (by push_cast; ring) (by simp)
  have hw' : P.pow (c + d * x) (n + 1 + -1) = P.pow (c + d * x) n := by simp
  simp only [hu.2, hw.2, hu'.2, hw']
  refine ⟨⟨hu.1, hW⟩, ⟨⟨hU, hw.1⟩, mul_ne_zero (mul_ne_zero two_ne_zero hd) hm⟩, ?_⟩
  generalize P.pow (a + b * x) (n + 1) = A
  generalize P.pow (c + d * x) n = B
  field_simp [hxU, hd, hm]
  linear_combination A * B * heq

/-- Instance: `a=c=d=1`, `b=-1`, `n=1/2`, `m=3/2`, at `x=0`. -/
theorem rubi01_01_01_02Rule018TwoLinearPowersReductionSeparatePowers_holds_complex :
    (rule18).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| linear_powers_reduction InterpretationLaws.complex

end OSR.Rubi
