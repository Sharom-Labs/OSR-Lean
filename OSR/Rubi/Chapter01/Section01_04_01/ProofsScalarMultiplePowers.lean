module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.FactorOfArbitraryFunction
import OSR.Toolkit.ReadsDerivative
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

/-- The coefficient multiplying the residual integral in the printed rule. -/
def scalarMultiplePowersPrintedFactor : Expr :=
  match (printed).result with
  | .app2 .mul f (.var "I1") => f
  | _ => .int 0

local macro "read_scalar" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio,
    rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting, scalarMultiplePowersPrintedFactor, List.eraseIdx, Nat.reduceSub, AllConditionsHold, ConditionHolds,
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
    TermIsDefined I P ex scalarMultiplePowersPrintedFactor ∧
      AllIntegrandsDefined I P ex (printed).integrals ∧
      exprValue I P ex scalarMultiplePowersPrintedFactor = (env "b" / env "a") ^ env "n" ∧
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
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_constant_quotient (n := "I1") (C := scalarMultiplePowersPrintedFactor) (by decide) ?_ ?_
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
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingPositiveRatio.heads variant .complex := .of_off_all_cuts (by decide) <| by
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
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads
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
  refine L.not_reductionHoldsAt_of_factor_jump (C := scalarMultiplePowersPrintedFactor) (c₀ := -Complex.I) (c₁ := Complex.I)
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

/-- With principal complex constants the extracted factor still jumps from `-i` to `i`
when the base function jumps from `1` at zero to `-1` elsewhere and `a = i`, `b = -i`. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads printed .complex := by
  intro h
  let env (s : String) : ℂ := if s = "b" then -Complex.I else if s = "m" ∨ s = "a" then Complex.I else
    if s = "n" then 1 / 2 else 1
  let E := scalarFunctions fun s (x : ℂ) => if s = "k" then 0 else if s = "v" then
    if x = 0 then 1 else -1 else 1
  have L := InterpretationLaws.complexWithHeads E
  have hadm : E.Admits HeadSemantics.complex rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads := by
    simp [HeadInterpretation.Admits, rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting.heads]
  have hc : AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (printed).conditions := by
    read_scalar
    simp only [env, E, scalarFunctions, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, List.headD_cons, true_and]
    refine ⟨imag_ne_int (by simp), ⟨fun ⟨k, hk⟩ => one_half_ne_int k hk, imag_ne_int (by norm_num),
      ⟨0, by simp⟩, Complex.I_ne_zero, neg_ne_zero.mpr Complex.I_ne_zero⟩⟩
  have hI : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hnI : -Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hK : (printed).ConstantsAreOffCuts E env := by
    constants_off_cuts [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting, env, E, scalarFunctions, Complex.mem_slitPlane_iff]
  refine L.not_reductionHoldsAt_of_factor_jump (C := scalarMultiplePowersPrintedFactor) (c₀ := -Complex.I) (c₁ := Complex.I)
    (n := "I1") (by decide) ?_ (by intro he; have := congrArg Complex.im he; norm_num at this)
    ?_ ?_ (fun t ht => h.reduction_at ⟨rfl, rfl, rfl⟩ hadm env hK (all_conditions_of_list L env hc) t ht)
  · intro v
    read_scalar
    simp only [env, E, scalarFunctions, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, List.headD_cons, true_and, one_mul, neg_one_mul, mul_one, mul_neg, neg_mul]
    by_cases hv : v = 0
    · simpa [hv, PowerExtension.complexWithHeads] using And.intro (Or.inl hI : PowerExtension.complex.powDefined Complex.I Complex.I)
        (Or.inl hnI : PowerExtension.complex.powDefined (-Complex.I) (1 / 2))
    · simpa [hv, PowerExtension.complexWithHeads] using And.intro (Or.inl hnI : PowerExtension.complex.powDefined (-Complex.I) Complex.I)
        (Or.inl hI : PowerExtension.complex.powDefined Complex.I (1 / 2))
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

/-- Keep the printed expression and require only that its quotient be differentiable
where defined, not that the arbitrary function in that quotient be differentiable. -/
def rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables : CalculusRule :=
  { printed with
    id := (printed).id ++ "DifferentiableQuotientFunctionVariables"
    conditions := .pred ⟨"osr1", "differentiable"⟩ "x" (.args [scalarMultiplePowersPrintedFactor]) (.args []) :: (printed).conditions }

/-- The differentiability predicate used by the variant. -/
noncomputable def rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads : List HeadSemantics :=
  [Heads.differentiable]

local notation "quotientVariant" => rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables
local notation "quotientHeads" => rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads

private theorem complex_quotient_shift {a b v n : ℂ} (k : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) :
    b ^ k * (b * v) ^ (n + -(k : ℂ)) * (a ^ k * (a * v) ^ (n + -(k : ℂ)))⁻¹ =
      (b * v) ^ n * ((a * v) ^ n)⁻¹ := by
  rw [← sub_eq_add_neg, Complex.cpow_sub _ _ (mul_ne_zero hb hv), Complex.cpow_sub _ _ (mul_ne_zero ha hv),
    Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow, mul_zpow]
  have hn : (a * v) ^ n ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero ha hv))
  field_simp [zpow_ne_zero k ha, zpow_ne_zero k hb, zpow_ne_zero k hv]

local macro "read_quotient_guard" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, evalBodiesAsFunctionsWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers, true_and, and_true] $[$loc]?)

/-- The quotient has only countably many possible phase values. Differentiability
thus forces it to be locally constant, with no restriction on the scalar ratio. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads quotientHeads quotientVariant .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads, Heads.differentiable], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_complex (l := quotientHeads) (by simp [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (n := "I1") (C := scalarMultiplePowersPrintedFactor)
    (by decide) (by decide) fun env hc t hF => ?_
  read_quotient_guard at hc
  obtain ⟨⟨-, hdiff⟩, hc⟩ := hc
  simp only [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables] at hF ⊢
  read_scalar at hc hF ⊢
  obtain ⟨hm, hn, -, ⟨hk, k, ek⟩, ha, hb⟩ := hc
  let V (x : ℂ) := E.fn "v" [x]
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let C (v : ℂ) := exprValue I P (Function.update env "x" v) scalarMultiplePowersPrintedFactor
  have hF' : ∀ᶠ w in 𝓝 t, E.fnDefined "u" [w] ∧ E.fnDefined "v" [w] ∧
      env "a" * V w ∈ Complex.slitPlane ∧ env "b" * V w ∈ Complex.slitPlane := hF.mono fun w hw => ⟨hw.1.1, hw.1.2.1, hw.1.2.2.resolve_right (fun h => hm h.2),
    hw.2.2.resolve_right (fun h => hn h.2)⟩
  have dC (w : ℂ) (hv : E.fnDefined "v" [w]) (da : env "a" * V w ∈ Complex.slitPlane)
      (db : env "b" * V w ∈ Complex.slitPlane) : TermIsDefined I P (Function.update env "x" w) scalarMultiplePowersPrintedFactor := by
    dsimp only [I, P]
    read_scalar
    simp only [ek]
    refine ⟨⟨⟨hk, .inr ⟨hb, k, rfl⟩⟩, hv, hk, .inl db⟩,
      ⟨⟨hk, .inr ⟨ha, k, rfl⟩⟩, hv, hk, .inl da⟩, ?_⟩
    exact mul_ne_zero (L.pow_ne (.inr ⟨ha, k, rfl⟩)) (L.pow_ne (.inl da))
  have he : ∀ᶠ w in 𝓝 t, C w = (env "b" * V w) ^ env "n" * ((env "a" * V w) ^ env "n")⁻¹ :=
    hF'.mono fun w hw => by
      dsimp only [C, I, P]
      read_scalar
      simp only [ek, PowerExtension.complexWithHeads, Complex.cpow_intCast]
      exact complex_quotient_shift k ha hb (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hw.2.2.1))
  have hd : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ C w := hF'.eventually_nhds.mono fun w hw => by
    have h := (dd _).1 hdiff w (hw.mono fun z hz =>
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (dC z hz.2.1 hz.2.2.1 hz.2.2.2))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" z) scalarMultiplePowersPrintedFactor).1.symm)
  have hz := hasDerivAt_cpow_mul_inv_cpow (X := fun w => env "b" * V w) (W := fun w => env "a" * V w)
    (m := env "n") 1 (hF'.mono fun w hw =>
      ⟨Complex.slitPlane_ne_zero hw.2.2.2, Complex.slitPlane_ne_zero hw.2.2.1, by ring⟩)
    ((hd.and he.eventually_nhds).mono fun w hw => by
      have eq : (fun v => (env "b" * V v) ^ env "n" * ((env "a" * V v) ^ env "n")⁻¹) =ᶠ[𝓝 w] C :=
        hw.2.mono fun _ h => h.symm
      simpa only [one_mul] using hw.1.congr_of_eventuallyEq eq)
  have ha' := Complex.slitPlane_ne_zero hF'.self_of_nhds.2.2.1
  obtain ⟨hu, hv, da, db⟩ := hF'.self_of_nhds
  have hdC : HasDerivAt C 0 t := hz.congr_of_eventuallyEq (he.mono fun _ hw => by simpa only [one_mul] using hw)
  dsimp only [C, I, P] at hdC
  read_scalar at hdC
  refine ⟨hdC, ⟨hu, hv, .inl da⟩, ?_, ?_⟩
  · have h := dC t hv da db
    read_scalar at h
    exact h
  · have H : C t * (E.fn "u" [t] * (env "a" * V t) ^ (env "m" + env "n")) =
        E.fn "u" [t] * (env "a" * V t) ^ env "m" * (env "b" * V t) ^ env "n" := by
      rw [he.self_of_nhds, Complex.cpow_add _ _ ha']
      have hn' : (env "a" * V t) ^ env "n" ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl ha')
      linear_combination (env "b" * V t) ^ env "n" * E.fn "u" [t] * (env "a" * V t) ^ env "m" *
        inv_mul_cancel₀ hn'
    dsimp only [C, I, P] at H
    read_scalar at H
    exact H

open OSR.Calculus in
/-- `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.withConstantsOffCut with id := "integration.rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut" }

/-- The heads of `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut`. -/
noncomputable def rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: quotientHeads

theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariablesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads] <;> decide) rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_off_all_cuts

/-- A negative scalar ratio is allowed: take `a = 1`, `b = -1`, `m = i`, `n = 1/2`
and the constant functions `u = 1`, `v = i` and `k = 0`. -/
theorem rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_applies_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ), E.Admits HeadSemantics.complex quotientHeads ∧
      env "b" / env "a" = -1 ∧
      (∀ c ∈ (quotientVariant).conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) (quotientVariant).body := by
  let env (s : String) : ℂ := if s = "b" then -1 else if s = "m" then Complex.I else
    if s = "n" then 1 / 2 else 1
  let E₀ : HeadInterpretation ℂ := HeadInterpretation.ofList
    [(⟨"osr1", "differentiable"⟩, Heads.isDifferentiableWhereDefinedMeaning)]
  let E : HeadInterpretation ℂ := { E₀ with
    fn := fun s _ => if s = "k" then 0 else if s = "v" then Complex.I else 1
    fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex quotientHeads := by
    intro h hh m hm
    obtain rfl : h = Heads.differentiable := List.mem_singleton.1 hh
    have e : Heads.isDifferentiableWhereDefinedMeaning = m := Option.some.inj hm
    subst m
    simp [E, E₀, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning,
      Heads.differentiable, Heads.isDifferentiableWhereDefinedMeaning]
  have L := InterpretationLaws.complexWithHeads E
  have dd := differentiableHeadHasItsMeaning_complex (l := quotientHeads)
    (by simp [rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have hI : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hnI : -Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have base (x : ℂ) : TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) (printed).body := by
    read_scalar
    simp only [env, E, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, true_and, one_mul, neg_one_mul]
    exact ⟨.inl hI, .inl hnI⟩
  refine ⟨E, env, hE, by simp [env], all_conditions_of_list L env ?_,
    .of_forall fun x => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (base x)⟩
  read_quotient_guard
  refine ⟨⟨⟨0, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_⟩, (dd _).2 ?_⟩, ?_⟩
  · read_scalar
    simp only [env, E, FieldInterpretation.withHeadInterpretation, String.reduceEq, ite_true, ite_false,
      true_and, one_mul, neg_one_mul, neg_zero, add_zero, mul_one, PowerExtension.complexWithHeads,
      Complex.cpow_zero, Complex.one_cpow]
    exact ⟨⟨.inr ⟨neg_ne_zero.mpr one_ne_zero, 0, by simp⟩, .inl hnI⟩,
      ⟨.inr ⟨one_ne_zero, 0, by simp⟩, .inl hI⟩, Complex.cpow_ne_zero_iff.mpr (.inl Complex.I_ne_zero)⟩
  · intro x _
    simp only [evalWithPowers, scalarMultiplePowersPrintedFactor,
      rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting, evalArgumentsWithPowers,
      Function.update_apply, String.reduceEq, not_false_eq_true,
      E, FieldInterpretation.withHeadInterpretation, ite_true, ite_false]
    exact differentiableAt_const (𝕜 := ℂ) (x := x) _
  · read_scalar
    simp only [env, E, FieldInterpretation.withHeadInterpretation, String.reduceEq,
      ite_true, ite_false, true_and]
    exact ⟨imag_ne_int (by simp), fun ⟨k, hk⟩ => one_half_ne_int k hk, imag_ne_int (by norm_num),
      ⟨0, by simp⟩, one_ne_zero, neg_ne_zero.mpr one_ne_zero⟩

end OSR.Rubi
