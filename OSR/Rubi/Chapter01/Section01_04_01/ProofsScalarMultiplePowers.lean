module

public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ScalarMultiplePowers

@[expose] public section
noncomputable section

/-! # Combining powers of two scalar multiples of a function -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "printed" => rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting
local notation "scalarRatio" => (Expr.app2 BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "a") (Expr.int (-1))))

/-- Combine the two powers when the scalar ratio is positive real, so no change in
argument can introduce a phase jump, even for a discontinuous function. -/
def rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio : CalculusRule :=
  { printed with
    id := (printed).id ++ "PositiveRatio"
    conditions := .gt scalarRatio (.int 0) :: (printed).conditions.eraseIdx 3
    result := .app2 .mul (.pow scalarRatio (.var "n")) (.var "I1") }

/-- No special-function heads are used by the positive-ratio replacement. -/
noncomputable def rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio.heads : List HeadSemantics := []

local notation "variant" => rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio

private def printedFactor : Expr :=
  match (printed).result with
  | .app2 .mul f (.var "I1") => f
  | _ => .int 0

local macro "read_scalar" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio,
    rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting, printedFactor, List.eraseIdx, Nat.reduceSub, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul] $[$loc]?)

private theorem real_at (E : HeadInterpretation ℝ) (env : String → ℝ) {x : ℝ}
    (hc : AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env (printed).conditions)
    (hF : TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" x) (printed).body) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let ex := Function.update env "x" x
    TermIsDefined I P ex printedFactor ∧
      AllIntegrandsDefined I P ex (printed).integrals ∧
      exprValue I P ex printedFactor = (env "b" / env "a") ^ env "n" ∧
      (env "b" / env "a") ^ env "n" * (exprValue I P ex (printed).integrals.head!.2) =
        exprValue I P ex (printed).body := by
  dsimp only
  simp only [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting, List.head!_cons]
  read_scalar at hc hF ⊢
  simp only [Int.cast_zero, realWithHeads_pow, pow_defined_iff_real] at hF hc ⊢
  obtain ⟨hm, hn, -, ⟨hk, k, ek⟩, ha, hb⟩ := hc
  obtain ⟨⟨hu, hv, da⟩, _, db⟩ := hF
  have ha' := da.pos hm
  have hb' := db.pos hn
  have H := scalar_multiple_powers_real (m := env "m") (n := env "n") k ha' hb'
  rw [ek, Real.rpow_intCast, Real.rpow_intCast]
  refine ⟨⟨⟨⟨hk, .of_int_exponent hb k⟩, hv, hk, .inl hb'⟩,
    ⟨⟨hk, .of_int_exponent ha k⟩, hv, hk, .inl ha'⟩, ?_⟩,
    ⟨hu, hv, .inl ha'⟩, ?_, ?_⟩
  · exact mul_ne_zero (zpow_ne_zero _ ha) (Real.rpow_pos_of_pos ha' _).ne'
  · simpa only [div_eq_mul_inv, sub_eq_add_neg] using H.2.1
  · rw [mul_left_comm, ← H.2.1, H.2.2]
    ring

/-- Over the reals the printed coefficient is constant wherever the source is defined. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads printed .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_constant_quotient (n := "I1") (C := printedFactor) (by decide) ?_ ?_
  · intro env hc x hx
    obtain ⟨dC, dH, eC, eF⟩ := real_at E env hc hx
    exact ⟨dH, dC, eC ▸ eF⟩
  · intro env hc x y hx hy
    exact (real_at E env hc hx).2.2.1.trans (real_at E env hc hy).2.2.1.symm

private theorem positive_complex_ratio {a b : ℂ} (h : FieldInterpretation.complex.lt 0 (b * a⁻¹)) :
    ∃ r : ℝ, 0 < r ∧ b * a⁻¹ = r := by
  obtain ⟨-, hi, hr⟩ := h
  exact ⟨_, by simpa using hr, Complex.ext rfl (by simpa using hi)⟩

/-- The combined power has a constant coefficient for a positive real scalar ratio. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio.heads variant .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reduction_holds_of_constant_quotient (n := "I1") (C := .pow scalarRatio (.var "n")) (by decide) ?_ ?_
  · intro env hc x hx
    read_scalar at hc hx ⊢
    obtain ⟨⟨ha', hq⟩, hm, hn, hmn, ha, hb⟩ := hc
    obtain ⟨⟨hu, hv, da⟩, _, db⟩ := hx
    have da' : env "a" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ∈ Complex.slitPlane :=
      da.resolve_right fun h => hm h.2
    obtain ⟨r, hr, eq⟩ := positive_complex_ratio hq
    have hqr : env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := eq ▸ Or.inl (by simpa using hr)
    refine ⟨⟨hu, hv, .inl da'⟩, ⟨ha', .inl hqr⟩, ?_⟩
    change (env "b" * (env "a")⁻¹) ^ env "n" * (_ * (env "a" * _) ^ (env "m" + env "n")) =
      _ * (env "a" * _) ^ env "m" * (env "b" * _) ^ env "n"
    have e (v : ℂ) : (env "b" * (env "a")⁻¹) * (env "a" * v) = env "b" * v := by field_simp
    have et (v : ℂ) : (r : ℂ) * (env "a" * v) = env "b" * v := eq ▸ e v
    rw [eq, mul_left_comm, scalar_multiple_powers_complex hr (Complex.slitPlane_ne_zero da'), et]
    ring
  · intro env hc x y hx hy
    read_scalar

private def scalarFunctions {K : Type} [Zero K] (f : String → K → K) : HeadInterpretation K :=
  { HeadInterpretation.none with fn := fun s xs => f s (xs.headD 0), fnDefined := fun _ _ => True }

private theorem all_conditions_of_list {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    {cs : List Condition} (h : AllConditionsHold I P env cs) : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    exact List.forall_mem_cons.2 ⟨(L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 h.1, ih h.2⟩

private theorem complex_phase_jump :
    (-Complex.I) ^ ((1 : ℂ) / 2) * (Complex.I ^ ((1 : ℂ) / 2))⁻¹ = -Complex.I ∧
    Complex.I ^ ((1 : ℂ) / 2) * ((-Complex.I) ^ ((1 : ℂ) / 2))⁻¹ = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_I, Complex.log_neg_I, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]
  constructor
  · rw [show -(↑Real.pi / 2) * Complex.I * (1 / 2) + -(↑Real.pi / 2 * Complex.I * (1 / 2)) =
      -↑Real.pi / 2 * Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]
  · rw [show ↑Real.pi / 2 * Complex.I * (1 / 2) + -(-(↑Real.pi / 2) * Complex.I * (1 / 2)) =
      ↑Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

private theorem imag_ne_int {z : ℂ} (h : z.im ≠ 0) : ¬ ∃ k : ℤ, z = k := by
  rintro ⟨k, rfl⟩
  exact h (by simp)

/-- At `a = 1`, `b = -1`, `m = i`, `n = 1/2`, let `u = 1`, `k = 0` and let
`v` jump from `i` at zero to `-i` elsewhere. Both bases stay off the cut, but the
coefficient in the printed rule jumps from `-i` to `i`. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads printed .complex := by
  rintro ⟨_, h⟩
  let env (s : String) : ℂ := if s = "b" then -1 else if s = "m" then Complex.I else
    if s = "n" then 1 / 2 else 1
  let E := scalarFunctions fun s (x : ℂ) => if s = "k" then 0 else if s = "v" then
    if x = 0 then Complex.I else -Complex.I else 1
  have L := InterpretationLaws.complexWithHeads E
  have hadm : E.Admits HeadSemantics.complex rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads := by
    simp [HeadInterpretation.Admits, rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads]
  have hc : AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (printed).conditions := by
    read_scalar
    simp only [env, E, scalarFunctions, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, List.headD_cons, true_and]
    refine ⟨imag_ne_int (by simp), ⟨fun ⟨k, hk⟩ => one_half_ne_int k hk, imag_ne_int (by norm_num),
      ⟨0, by simp⟩, one_ne_zero, neg_ne_zero.mpr one_ne_zero⟩⟩
  have hI : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hnI : -Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  refine L.not_reductionHoldsAt_of_factor_jump (C := printedFactor) (c₀ := -Complex.I) (c₁ := Complex.I)
    (n := "I1") (by decide) ?_ (by intro he; have := congrArg Complex.im he; norm_num at this)
    ?_ ?_ (h E hadm env (all_conditions_of_list L env hc))
  · intro v
    read_scalar
    simp only [env, E, scalarFunctions, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, List.headD_cons, true_and, one_mul, neg_one_mul]
    by_cases hv : v = 0 <;> simp only [hv, ite_true, ite_false, neg_neg] <;>
      exact ⟨.inl (by assumption), .inl (by assumption)⟩
  · read_scalar
    simpa [env, E, scalarFunctions, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
      using complex_phase_jump.1
  · intro v hv
    read_scalar
    simpa [env, E, scalarFunctions, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hv]
      using complex_phase_jump.2

private def witnessFunctions {K : Type} [Zero K] [One K] : HeadInterpretation K :=
  scalarFunctions fun s _ => if s = "k" then 0 else 1

/-- For example, `a = 1`, `b = 2`, `m = 1/4`, `n = 1/2`, with constant functions. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_applies_real :
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ),
      (∀ c ∈ (printed).conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" x) (printed).body := by
  let env (s : String) : ℝ := if s = "m" then 1 / 4 else if s = "n" then 1 / 2 else if s = "b" then 2 else 1
  refine ⟨witnessFunctions, env, all_conditions_of_list (InterpretationLaws.realWithHeads _) env ?_, .of_forall fun x => ?_⟩
  · read_scalar
    simp only [env, witnessFunctions, scalarFunctions, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, List.headD_cons, true_and]
    have h (j : ℤ) (hj : 0 < j) (hj' : j < 4) : ¬ ∃ k : ℤ, (j : ℝ) / 4 = k := by
      rintro ⟨k, hk⟩
      have he : j = 4 * k := by exact_mod_cast (div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)).1 hk |>.trans (mul_comm _ _)
      omega
    refine ⟨by simpa using h 1 (by omega) (by omega), ?_, ?_, ⟨0, by simp⟩, by norm_num, by norm_num⟩
    · exact fun ⟨k, hk⟩ => one_half_ne_int k hk
    · convert h 3 (by omega) (by omega) using 2; norm_num
  · exact ((InterpretationLaws.realWithHeads witnessFunctions).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by
      read_scalar
      simp [env, witnessFunctions, scalarFunctions, FieldInterpretation.withHeadInterpretation,
        pow_defined_iff_real, RealPowerIsDefined, show (0 : ℝ) < 1 by norm_num, show (0 : ℝ) < 2 by norm_num])

/-- A positive ratio of two: use `m = i`, `n = 1/2` and constant weight and base functions. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio_applies_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ),
      (∀ c ∈ (variant).conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) (variant).body := by
  let env (s : String) : ℂ := if s = "m" then Complex.I else if s = "n" then 1 / 2 else if s = "b" then 2 else 1
  refine ⟨witnessFunctions, env, all_conditions_of_list (InterpretationLaws.complexWithHeads _) env ?_, .of_forall fun x => ?_⟩
  · read_scalar
    simp only [env, String.reduceEq, ite_true, ite_false, inv_one, mul_one, one_ne_zero, not_false_eq_true, true_and]
    exact ⟨(by norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]),
      imag_ne_int (by simp), fun ⟨k, hk⟩ => one_half_ne_int k hk, imag_ne_int (by norm_num), by norm_num⟩
  · exact ((InterpretationLaws.complexWithHeads witnessFunctions).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by
      read_scalar
      simp only [env, witnessFunctions, scalarFunctions, FieldInterpretation.withHeadInterpretation,
        String.reduceEq, ite_true, ite_false, List.headD_cons, true_and, mul_one]
      exact ⟨.inl Complex.one_mem_slitPlane, .inl (Or.inl (by norm_num))⟩)

end OSR.Rubi
