module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReciprocalQuadraticOrders

/-! # Reciprocal substitution for quadratic powers with the unsplit quadratic. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic : CalculusRule := { rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution with
  id := "integration.rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:17"
  result := .app2 .mul (.int (-1)) (.var "I1")
  integrals :=
    let y := Expr.var "x"
    let yy := Expr.pow y (.int 2)
    let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
    let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
    let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos arg))) (.var "n")
    [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul q (.pow yy (.int (-1)))) (.var "p")) w) (.pow yy (.int (-1))))]
  conditions := [] }

/-- No additional heads are used. -/
def rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

private theorem rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.conditions rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.body
      rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.result rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.integrals rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic, rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hU, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  obtain ⟨dQ, hQ⟩ := reciprocal_quadratic_unsplit t0 hU
  have dY : t⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ y0
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | (rw [hQ]; rw [← inv_pow, inv_inv]; field_simp)

theorem rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.heads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.heads], fun E _ => rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.heads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic.heads], fun E _ => rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionUnsplitQuadratic_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

def rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic : CalculusRule := { rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution with
  id := "integration.rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic"
  legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:18"
  result := .app2 .mul (.int (-1)) (.var "I1")
  integrals :=
    let y := Expr.var "x"
    let yy := Expr.pow y (.int 2)
    let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
    let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
    let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin arg))) (.var "n")
    [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul q (.pow yy (.int (-1)))) (.var "p")) w) (.pow yy (.int (-1))))]
  conditions := [] }

/-- No additional heads are used. -/
def rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

private theorem rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.conditions rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.body
      rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.result rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.integrals rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic, rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hU, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  obtain ⟨dQ, hQ⟩ := reciprocal_quadratic_unsplit t0 hU
  have dY : t⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ y0
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | (rw [hQ]; rw [← inv_pow, inv_inv]; field_simp)

theorem rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads], fun E _ => rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads], fun E _ => rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

end OSR.Rubi
