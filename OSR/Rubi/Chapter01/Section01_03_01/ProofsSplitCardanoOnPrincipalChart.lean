module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_03_01.ProofsCardanoFactorsOffBranchCuts
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules004To015
import OSR.Rubi.Chapter01.Section01_03_01.ProofsPrincipalCardanoConstants
import OSR.Toolkit.RewrittenFunctions

@[expose] public noncomputable section

/-! # The printed split Cardano factors on the principal-power chart -/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section01_03_01

abbrev cardanoPrintedScale : Expr := .app2 .mul (.int 1)
  (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))

abbrev cardanoPrintedPowers : Expr := .app2 .mul
  (.pow (cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot)) (.var "p"))
  (.pow (cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot)) (.var "p"))

abbrev cardanoSplitError : Expr := .app2 .sub (.pow cardanoCubic (.var "p"))
  (.app2 .mul cardanoPrintedScale cardanoPrintedPowers)

abbrev cardanoSplitChart : Condition := .pred Heads.rewritesSymbol "x"
  (.args [.app2 .mul (.int 0) (cardanoBody true), cardanoSplitError]) .nil

end Section01_03_01

open Section01_03_01

/-- The scale and both powered factors must have values, and splitting must preserve the
principal power on the source. The test compares the powers without the common affine weight. -/
def rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit : CalculusRule :=
  { rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit"
    legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:15"
    conditions := [cardanoSplitChart] }

noncomputable def rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.heads : List HeadSemantics :=
  [Heads.rewrites]

set_option maxRecDepth 1024 in
private theorem split_cardano_factors_are_literal :
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.integrals =
      [("I1", cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot))] := rfl

set_option maxRecDepth 1024 in
theorem rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit_holds_complex :
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.HoldsForAllExponentsWithHeads
      rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.heads .complex := by
  refine ⟨by simp [rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.heads,
    AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  refine ⟨fun h => False.elim (h rfl), (fun _ _ _ _ _ he => by cases he), ?_⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let D (V : List String) v := HasValueOffCuts I P .complex V (Function.update env "x" v)
  let val v := evalWithPowers I P (Function.update env "x" v)
  have hBody : ∀ᶠ v in 𝓝 t, D ["x"] v (cardanoBody true) := hF
  have hr := reads_rewrites_complex (by simp [rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.heads]) hE
  have h := hr _ _ (hc cardanoSplitChart List.mem_cons_self).2.2 t (hBody.mono fun _ hv => ⟨trivial, hv⟩)
  have data : ∀ᶠ v in 𝓝 t, D ["x", "I1"] v cardanoPrintedScale ∧
      D ["x", "I1"] v cardanoPrintedPowers ∧
      val v (.pow cardanoCubic (.var "p")) = val v cardanoPrintedScale * val v cardanoPrintedPowers := by
    refine h.mono fun v hv => ⟨hv.1.2.1, hv.1.2.2, ?_⟩
    exact sub_eq_zero.mp (by simpa only [cardanoSplitError, val, evalWithPowers, Int.cast_zero, zero_mul] using hv.2.symm)
  have hJ : ∀ᶠ v in 𝓝 t, D ["x", "I1"] v (cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot)) := by
    filter_upwards [hBody, data] with v hb hv
    exact ⟨⟨hb.1, hv.2.1.1⟩, hv.2.1.2⟩
  simp only [split_cardano_factors_are_literal, List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
  refine ⟨hJ, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · refine data.mono fun v hv => ?_
    exact ⟨hv.1, trivial⟩
  · have hc' : HasDerivAt (Φ "I1") (val t (cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot))) t := hΦ
    convert hc'.const_mul (val t cardanoPrintedScale) using 1
    · funext v
      change val t cardanoPrintedScale * Φ "I1" v = val t cardanoPrintedScale * Φ "I1" v
      rfl
    · change val t (cardanoBody true) = val t cardanoPrintedScale * val t (cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot))
      have hh := data.self_of_nhds.2.2
      change val t cardanoWeight * val t (.pow cardanoCubic (.var "p")) = _
      rw [hh]
      simp only [cardanoIntegrand, ite_true, cardanoPrintedPowers, val, evalWithPowers]
      ring

private theorem integer_cardano_error (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ) (k : ℤ)
    (hk : env "p" = k) (hd : env "d" ≠ 0)
    (hz : (-9 * env "a" * env "d" ^ 2 + ComplexFunctions.sqrt 3 * env "d" *
      ComplexFunctions.sqrt (4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2)) ≠ 0)
    (hF : HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex ["x"] (Function.update env "x" v) (cardanoBody true)) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    HasValueOffCuts I P .complex ["x"] (Function.update env "x" v) cardanoSplitError ∧
      evalWithPowers I P (Function.update env "x" v) cardanoSplitError = 0 := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let val := evalWithPowers I P (Function.update env "x" v)
  let l := val (cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot))
  let q := val (cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot))
  let c := val cardanoCubic
  let d := env "d"
  have hp := hF.2.2.2.resolve_left (by simp [Expr.closed])
  change P.powDefined c (env "p") at hp
  have laws := InterpretationLaws.complexWithHeads E
  have hc := laws.pow.ne_zero _ _ hp
  have prod : l * q = d ^ 2 * c := principal_cardano_product E env v hz
  have hprod := mul_ne_zero (pow_ne_zero 2 hd) hc
  have hl := left_ne_zero_of_mul (prod ▸ hprod : l * q ≠ 0)
  have hq := right_ne_zero_of_mul (prod ▸ hprod : l * q ≠ 0)
  obtain ⟨dl, dq⟩ := principal_cardano_factors_defined E env v hz
  have powVal : ∀ (a b : ℂ), P.pow a b = a ^ b := fun _ _ => rfl
  have scaleVal : val cardanoPrintedScale = (d ^ (2 * k : ℤ))⁻¹ := by
    simp only [val, cardanoPrintedScale, evalWithPowers, powVal, Function.update_apply, String.reduceEq, ite_false,
      hk, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Complex.cpow_neg_one, one_mul]
    rw [← Int.cast_ofNat (R := ℂ) 2, ← Int.cast_mul, Complex.cpow_intCast]
  refine ⟨⟨hF.2, ⟨⟨trivial, ?_⟩, ⟨⟨dl, trivial, .inr ?_⟩, ⟨dq, trivial, .inr ?_⟩⟩⟩⟩, ?_⟩
  · have scale_ne : val (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) ≠ 0 := by
      exact Complex.cpow_ne_zero_iff.mpr (.inl hd)
    exact ⟨⟨trivial, ⟨trivial, trivial⟩, .inr hd⟩, trivial, .inr scale_ne⟩
  · change P.powDefined l (env "p")
    rw [hk]
    exact laws.pow.int_defined l k hl
  · change P.powDefined q (env "p")
    rw [hk]
    exact laws.pow.int_defined q k hq
  · change P.pow c (env "p") - val cardanoPrintedScale * (P.pow l (env "p") * P.pow q (env "p")) = 0
    rw [scaleVal, hk, powVal, powVal, powVal, Complex.cpow_intCast, Complex.cpow_intCast,
      Complex.cpow_intCast, ← mul_zpow, prod, mul_zpow, zpow_mul]
    norm_cast
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero 2 hd)), one_mul, sub_self]

private theorem cardano_base_ne_zero (a b d : ℂ) (hb : b ≠ 0) (hd : d ≠ 0) :
    -9 * a * d ^ 2 + ComplexFunctions.sqrt 3 * d *
      ComplexFunctions.sqrt (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) ≠ 0 := by
  intro hz
  have hh : ComplexFunctions.sqrt 3 * d *
      ComplexFunctions.sqrt (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) = 9 * a * d ^ 2 := by
    linear_combination hz
  have hs := congrArg (fun z : ℂ => z ^ 2) hh
  simp only [mul_pow] at hs
  rw [show ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 from Complex.cpow_ofNat_inv_pow _ 2,
    show ComplexFunctions.sqrt (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) ^ 2 = _ from
      Complex.cpow_ofNat_inv_pow _ 2] at hs
  have hb' : 12 * b ^ 3 * d ^ 3 = 0 := by linear_combination hs
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) (pow_ne_zero _ hd)) hb'

set_option maxRecDepth 1024 in
/-- The printed nonzero `b` and `d` already exclude a zero Cardano denominator.
The printed integer order makes splitting the two factors phase-independent. -/
theorem rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting_holds_complex :
    rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting.HoldsForAllExponents .complex := by
  intro env hc t hF
  let E := FieldInterpretation.complex.ext
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let D v := HasValueOffCuts I P .complex ["x", "I1"] (Function.update env "x" v)
  let val v := evalWithPowers I P (Function.update env "x" v)
  have hp := hc (.int (.var "p")) (by simp [rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting])
  have hb := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting])
  have hd := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting])
  have hb' : env "b" ≠ 0 := by simpa [evalWithPowers] using hb.2.2
  have hd' : env "d" ≠ 0 := by simpa [evalWithPowers] using hd.2.2
  obtain ⟨k, hpk⟩ := hp.2
  have hk : env "p" = (k : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hpk
  have hz := cardano_base_ne_zero (env "a") (env "b") (env "d") hb' hd'
  have data : ∀ᶠ v in 𝓝 t, D v cardanoPrintedScale ∧ D v (cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot)) ∧
      val v (.pow cardanoCubic (.var "p")) = val v cardanoPrintedScale * val v cardanoPrintedPowers := by
    refine hF.mono fun v hv => ?_
    have er := integer_cardano_error E env v k hk hd' hz hv
    exact ⟨er.1.2.1, ⟨⟨hv.1, er.1.2.2.1⟩, er.1.2.2.2⟩, sub_eq_zero.mp er.2⟩
  simp only [rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting, List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
  refine ⟨data.mono (fun v hv => hv.2.1), fun Φ hΦ => ⟨data.mono (fun v hv => ⟨hv.1, trivial⟩), ?_⟩⟩
  have hj : HasDerivAt (Φ "I1") (val t (cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot))) t := hΦ
  convert hj.const_mul (val t cardanoPrintedScale) using 1
  · funext v
    change val t cardanoPrintedScale * Φ "I1" v = val t cardanoPrintedScale * Φ "I1" v
    rfl
  · change val t (cardanoBody true) = val t cardanoPrintedScale * val t (cardanoIntegrand true (cardanoPrincipalRoot cardanoSquareRoot))
    change val t cardanoWeight * val t (.pow cardanoCubic (.var "p")) = _
    rw [data.self_of_nhds.2.2]
    simp only [cardanoIntegrand, ite_true, cardanoPrintedPowers, val, evalWithPowers]
    ring

/-- An arbitrary residual primitive has slope `W*(L^p*Q^p)`. Its scaled slope
is the given source slope exactly when the phase equation holds, since the source weight is nonzero. -/
theorem cardano_split_phase_necessary {F : ℂ → ℂ} {t scale weight sourcePower splitPower : ℂ}
    (hw : weight ≠ 0) (hj : HasDerivAt F (weight * splitPower) t)
    (h : HasDerivAt (fun v => scale * F v) (weight * sourcePower) t) :
    sourcePower = scale * splitPower := by
  refine mul_left_cancel₀ hw ?_
  calc
    weight * sourcePower = scale * (weight * splitPower) := h.unique (hj.const_mul scale)
    _ = weight * (scale * splitPower) := by ring

set_option maxRecDepth 1024 in
/-- The negative-discriminant instance also verifies the original split, at integer order `-1`. -/
theorem rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit_instance_complex
    (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit.heads) :
    let r := rubi01_03_01Rule015LinearPowerTimesCubicPowerRewritingOnPrincipalSplit
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun n => if n = "b" then -3 else if n = "p" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      ∀ᶠ v in 𝓝 (2 : ℂ), HasValueOffCuts I P .complex r.varyingVariables (Function.update env r.x v) r.body := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env : String → ℂ := fun n => if n = "b" then -3 else if n = "p" then -1 else 1
  have source := (rubi01_03_01Rule015UnsplitCardanoFactorsOnPrincipalConstants_instance_complex E).2
  have hS : ∀ᶠ v in 𝓝 (2 : ℂ), HasValueOffCuts I P .complex ["x"] (Function.update env "x" v) (cardanoBody true) := source
  have hz := principal_cardano_sample_base_nonzero
  have err (v : ℂ) (hv : HasValueOffCuts I P .complex ["x"] (Function.update env "x" v) (cardanoBody true)) :=
    integer_cardano_error E env v (-1) (by norm_num [env]) (by simp [env]) (by norm_num [env, hz]) hv
  refine ⟨?_, source⟩
  intro c hc
  obtain rfl := List.mem_singleton.1 hc
  refine ⟨trivial, ⟨⟨2, trivial, hS.self_of_nhds⟩, ⟨2, (err 2 hS.self_of_nhds).1⟩, trivial⟩, ?_⟩
  apply (hE Heads.rewrites List.mem_cons_self _ rfl _ []).2
  intro t ht
  refine ht.mono fun v hv => ⟨(err v hv.2).1, ?_⟩
  change evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.int 0) (cardanoBody true)) =
    evalWithPowers I P (Function.update env "x" v) cardanoSplitError
  rw [(err v hv.2).2]
  simp only [evalWithPowers, Int.cast_zero, zero_mul]

end OSR.Rubi
