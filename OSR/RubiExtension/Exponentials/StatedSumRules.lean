module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Hypergeometric2F1
public import OSR.Heads.ImaginaryUnit

@[expose] public section

noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

local notation "eV" => Expr.var
local notation "eI" => Expr.int
local notation "eAdd" => Expr.app2 BinaryOperation.add
local notation "eSub" => Expr.app2 BinaryOperation.sub
local notation "eMul" => Expr.app2 BinaryOperation.mul
local notation "eDiv" => Expr.app2 BinaryOperation.div
local notation "eExp" => Expr.app1 UnaryOperation.exp
local notation "eNeg" => Expr.app1 UnaryOperation.neg
local notation "eLn" => Expr.app1 UnaryOperation.ln

/-- The two orientations differ only in which mode is factored and the sign of its slope.
The weight uses affine coefficients; an expanded exponent is matched with `c = 1`.
Preference between the applicable orientations is an ordering decision. -/
def statedSumRule (hyperbolic : Bool) (sign : ℤ) : CalculusRule :=
  let sym := if hyperbolic then "06_07Hyperbolic" else "04_07Trig"
  let mode := if sign = 1 then "PositiveMode" else "NegativeMode"
  let k := if hyperbolic then eI 1 else .head ⟨"nums1", "i"⟩ .nil
  let f := if hyperbolic then eV "f" else eMul (eNeg k) (eV "f")
  let A := eDiv (eAdd (eV "g") (eMul (eI sign) f)) (eI 2)
  let B := eDiv (eSub (eV "g") (eMul (eI sign) f)) (eI 2)
  let e := eMul (eI sign) (eMul k (eV "e"))
  let d := eMul (eI sign) (eMul k (eV "d"))
  let u := eAdd d (eMul e (eV "x"))
  let q := eMul (eNeg (eDiv B A)) (eExp (eMul (eI (-2)) u))
  let rho := eMul (eI (-2)) e
  let n := eV "n"
  let F := eV "F"
  let b := eV "b"
  let c := eV "c"
  let rate := eMul (eMul b c) (eLn F)
  let den := eAdd rate (eMul n e)
  let beta := eDiv den rho
  let W := Expr.pow F (eMul c (eAdd (eV "a") (eMul b (eV "x"))))
  let angle := eAdd (eV "d") (eMul (eV "e") (eV "x"))
  let C := Expr.app1 (if hyperbolic then .cosh else .cos) angle
  let S := Expr.app1 (if hyperbolic then .sinh else .sin) angle
  let L := Expr.pow (eAdd (eMul (eV "g") C) (eMul (eV "f") S)) n
  let E := eExp (eMul n u)
  let K := eDiv L (eMul E (Expr.pow (eSub (eI 1) q) n))
  let G := Expr.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [eNeg n, beta, eAdd beta (eI 1), q])
  { id := "integration.rubiExtension" ++ sym ++ "Sum" ++ mode
    shape := .antideriv
    x := "x"
    body := eMul W L
    result := eMul K (eMul (eDiv (eMul W E) (eMul beta rho)) G)
    conditions := [.defined (eLn F), .ne (eV "e") (eI 0), .ne A (eI 0), .ne B (eI 0),
      .or (.nint beta) (.gt beta (eI 0)), .or (.nint n) (.ge (eI 0) n)]
    independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n"]
    priority := (if hyperbolic then 206900 else 204900) + (if sign = 1 then 0 else 1)
    description := "Exponential times a power of a two-mode sum"
    provenance := ⟨.authored, []⟩ }

/-- The default orientation factors the positive hyperbolic mode. -/
def rubiExtension06_07HyperbolicSumPositiveMode := statedSumRule true 1

/-- The alternate orientation factors the negative hyperbolic mode. -/
def rubiExtension06_07HyperbolicSumNegativeMode := statedSumRule true (-1)

/-- The default orientation factors the positive trigonometric mode. -/
def rubiExtension04_07TrigSumPositiveMode := statedSumRule false 1

/-- The alternate orientation factors the negative trigonometric mode. -/
def rubiExtension04_07TrigSumNegativeMode := statedSumRule false (-1)

/-- No global assertion across a cut is made. For a closed form, the written domain is the
intersection of the open domains of the source and result. Both sides are evaluated as written. -/
def _root_.OSR.Calculus.CalculusRule.HoldsAntiderivativeOnWrittenDomain {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (r : CalculusRule) (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (D : (String → 𝕜) → Expr → Prop) (C : (String → 𝕜) → Condition → Prop) : Prop :=
  r.shape = .antideriv ∧ ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
    (∀ᶠ w in nhds t, D (Function.update env r.x w) r.body ∧ D (Function.update env r.x w) r.result) →
      HasDerivAt (fun w => evalWithPowers I P (Function.update env r.x w) r.result)
        (evalWithPowers I P (Function.update env r.x t) r.body) t

/-- The registered heads of the hyperbolic form. -/
def hyperbolicSumHeads : List HeadSemantics := [Heads.hypergeometric2F1]

/-- The trigonometric form also uses the existing imaginary unit. -/
def trigSumHeads : List HeadSemantics := [Heads.hypergeometric2F1, Heads.imaginaryUnit]

/-- Interpret a written-domain statement using the registered heads and the principal
values of constant complex bases. -/
def _root_.OSR.Calculus.CalculusRule.HoldsAntiderivativeOnWrittenDomainWithHeads
    (r : CalculusRule) (hs : List HeadSemantics) : Domain → Prop
  | .real => AllHeadsHaveMeaning HeadSemantics.real hs ∧
      ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
        let I := FieldInterpretation.real.withHeadInterpretation E
        let P := PowerExtension.realWithHeads E
        r.HoldsAntiderivativeOnWrittenDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P)
  | .complex => AllHeadsHaveMeaning HeadSemantics.complex hs ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
        let I := FieldInterpretation.complex.withHeadInterpretation E
        let P := PowerExtension.complexWithHeads E
        r.HoldsAntiderivativeOnWrittenDomain I P (HasValueOffCuts I P .complex r.varyingVariables)
          (ConditionHoldsWithPrincipalValues I P .complex)
  | .boolean => False

end OSR.RubiExtension.Exponentials
