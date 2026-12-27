# Shared lemmas

<!-- Written by scripts/lemma_index.py from the comments at the top of the files; do not edit. -->

Where to look before you write a lemma, and where to put a new one: general lemmas go in a small file of
`OSR/Toolkit` named by its subject, lemmas for one section in its `Lemmas` files, and lemmas about the
statement of a rule in the `RuleLemmas` file of its section ([core v2](core-v2.md), section 8).

## General lemmas

| File | About |
|---|---|
| [`AbsoluteFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AbsoluteFactors.lean) | A factor that is constant near each point, with absolute values. |
| [`AbsoluteMonomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AbsoluteMonomial.lean) | Monomials with absolute values. |
| [`AbsoluteRatios.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AbsoluteRatios.lean) | Powers over ℝ of a multiple of a function, with absolute values. |
| [`AbsoluteSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AbsoluteSquares.lean) | A power of a square over ℝ, with an absolute value. |
| [`AcrossThinCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AcrossThinCuts.lean) | Extending an integration identity across thin complex cuts. |
| [`AddedTerm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AddedTerm.lean) | A rule for `0 D + F` gives one for `F`: the term `D` carries what a cut leaves out. |
| [`AffineMagnitudeReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineMagnitudeReduction.lean) | Normalize an affine base by the sum of its coefficient magnitudes. |
| [`AffinePowerLogCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffinePowerLogCut.lean) | The logarithm cut of a scaled power of an affine expression. |
| [`AffinePowerScaling.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffinePowerScaling.lean) | Scaling an affine power, including a constant base. |
| [`AffineQuadraticDegree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineQuadraticDegree.lean) | Degree reduction for two affine powers times a quadratic power. |
| [`AffineScaleInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineScaleInstances.lean) | Instances on the cut of a scaled affine base. |
| [`AffineSineEndpointAppell.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineSineEndpointAppell.lean) |  |
| [`AffineSinePoleAppell.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineSinePoleAppell.lean) |  |
| [`AffineSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineSubstitution.lean) | The substitution `y = a + b x`. |
| [`Algebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Algebraic.lean) | Powers of sums, products, and conjugates. |
| [`AmplitudeIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AmplitudeIntegral.lean) | Integrals in an amplitude. |
| [`AnalyticPowerExpressions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AnalyticPowerExpressions.lean) | Local analyticity of arithmetic expressions with constant exponents. |
| [`AnalyticReductionsWithRetainedCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AnalyticReductionsWithRetainedCuts.lean) | Extending analytic reductions from their off-cut forms. |
| [`AppellF1.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AppellF1.lean) | Appell's `F₁(a; b₁, b₂; a + 1; x, y)`. |
| [`AppellF1Calc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AppellF1Calc.lean) | `AppellF1` in rule proofs. |
| [`ArbitraryFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArbitraryFactor.lean) | A rule for a constant factor holds for every function as the factor. |
| [`ArbitraryFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArbitraryFunctions.lean) | A rule for constants holds for functions of `x`. |
| [`ArccoshOfFunction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArccoshOfFunction.lean) | `arccosh (u(x))` over ℝ. |
| [`ArccothExponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArccothExponential.lean) | The exponential of a multiple of arccoth w. |
| [`ArctanByParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanByParts.lean) | Integration by parts with `arctan (c + d T(x))`, where `T` is `tan`, `cot`, `tanh`, or `coth`. |
| [`ArctanHalf.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanHalf.lean) | `arctan (v ± √(v² + 1))` over ℂ. |
| [`ArctanLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanLinear.lean) | `(a + b arctan(c x))^n/(d + e x)` over ℂ. |
| [`ArctanLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanLogarithm.lean) | The arctangent as two logarithms, over ℂ. |
| [`ArctanPolyLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanPolyLog.lean) | `(a + b arctan(c x))^p Li_s(u)` over ℂ. |
| [`ArctanPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanPowers.lean) | The arctangent of `c x^n` and of `1/(c x^n)`. |
| [`ArctanSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanSum.lean) | `arctan(z) + arctan(1/z)` is `π/2` or `-π/2`. |
| [`ArctangentCoordinate.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctangentCoordinate.lean) | Recover the original coordinate and Jacobian in an arctangent substitution. |
| [`ArctanhByParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhByParts.lean) | Integration by parts with `arctanh (c + d T(x))`, where `T` is `tan`, `cot`, `tanh`, or `coth`. |
| [`ArctanhLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhLogarithm.lean) | The inverse hyperbolic tangent over `ℝ` as a difference of logarithms. |
| [`ArctanhOfFunction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhOfFunction.lean) | Derivatives of `arctanh u` and `arccoth u`, as the rules write them. |
| [`ArctanhParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhParts.lean) | Derivatives for integration by parts with `arctanh (c x)`, `arccoth (c x)`, and logarithms of polynomials. |
| [`ArctanhValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhValues.lean) | The hyperbolic sine and cosine of an inverse hyperbolic tangent. |
| [`AssumedExpansions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AssumedExpansions.lean) | Rules that assume a right expansion of the integrand. |
| [`BalancedRootFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BalancedRootFactors.lean) |  |
| [`BasePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BasePowers.lean) | Powers of a base that changes sign. |
| [`BesselJ.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BesselJ.lean) | Derivatives of the Bessel function `J`. |
| [`BinomialClosedFormsOffCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialClosedFormsOffCut.lean) | Closed forms of binomials with `₂F₁` and `F₁` off their cuts, for every integer exponent. |
| [`BinomialConditions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialConditions.lean) | Conditions and sample values for rules about binomials. |
| [`BinomialExpansion.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialExpansion.lean) | Rules that multiply out a power of a sum of two terms. |
| [`BinomialFractionGoals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialFractionGoals.lean) | Rules whose result is a term and a finite sum. |
| [`BinomialFractionResults.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialFractionResults.lean) | `x^j / (a + b x^n)` as RUBI writes its partial fractions. |
| [`BinomialFractionSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialFractionSums.lean) | Partial fractions of `x^j / (a + b x^n)` with constants `r` and `s`. |
| [`BinomialHypergeometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialHypergeometric.lean) | Complex binomial-power hypergeometric charts. |
| [`BinomialPartialFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialPartialFractions.lean) | Partial fractions of `x^m / (a + b x^n)` with cosines. |
| [`BinomialPowerDegree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialPowerDegree.lean) | Degree balance for powers of binomials and trinomials. |
| [`BinomialPowerLogCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialPowerLogCut.lean) | Thin logarithm cuts for scaled binomial powers. |
| [`BinomialPowerRecurrences.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialPowerRecurrences.lean) | Derivatives of products of powers of binomials, and the recurrences they give. |
| [`BinomialQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialQuotient.lean) | The substitution `y = x^n / (a + b x^n)` over ℂ. |
| [`BinomialRuleCopies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialRuleCopies.lean) | Copies of rules for powers of binomials. |
| [`BoundedDegree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BoundedDegree.lean) | Polynomials with a bounded degree. |
| [`BracketMoves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BracketMoves.lean) | Rules that only move brackets. |
| [`BranchCutBody.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutBody.lean) | Rules whose proof uses that the listed expressions are off their cuts. |
| [`BranchCutConstants.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutConstants.lean) | Branch cuts of arctangents without a condition on the coefficient. |
| [`BranchCutDirect.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutDirect.lean) | Rules with a branch cut where the integrand has other logarithms. |
| [`BranchCutListedExpressions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutListedExpressions.lean) | Listed expressions of a rule away from its branch cuts. |
| [`BranchCutLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutLogarithm.lean) | Logarithms off their branch cuts. |
| [`BranchCutOpenMap.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutOpenMap.lean) | The logarithm of a function that maps neighborhoods onto neighborhoods jumps where the function meets the branch cut. |
| [`BranchCutPoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutPoints.lean) | Rules that leave out a branch cut and isolated points. |
| [`BranchCutPolyLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutPolyLog.lean) | Polylogarithms off the branch cut of the logarithm. |
| [`BranchCutResult.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutResult.lean) | Rules that leave out a branch cut of the result only. |
| [`BranchCutShapes.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutShapes.lean) | Expressions that vary, by a check on their shape. |
| [`BranchCutSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutSubstitution.lean) | Substitution rules off their branch cuts. |
| [`BranchCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCuts.lean) | Rules that leave out branch cuts. |
| [`CardanoFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CardanoFactors.lean) | Cardano's factors of a cubic without a quadratic term. |
| [`CarriedIntegrand.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CarriedIntegrand.lean) | Integrands carried through a substitution. |
| [`CenteredQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CenteredQuartic.lean) | Rational primitives of a centered reciprocal quartic. |
| [`ChainRuleSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ChainRuleSubstitution.lean) | Substitution by the chain rule, and of the reciprocal. |
| [`ComplexArctanDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexArctanDerivative.lean) | Complex arctangent differentiation with the ordinary logarithm domain. |
| [`ComplexCubeRootLinearQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubeRootLinearQuotient.lean) | Cube roots of two linear forms over a third linear form, over ℂ. |
| [`ComplexCubeRootPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubeRootPowers.lean) | Powers with the exponents 1/3 and 2/3 over ℂ. |
| [`ComplexCubeRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubeRootQuadratic.lean) | Antiderivatives of `(a + b x²)^(-1/3) (c + d x²)⁻¹` over ℂ. |
| [`ComplexCubeRootQuadraticTrinomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubeRootQuadraticTrinomial.lean) | The antiderivative of `1/((d + e x) (a + b x + c x²)^(1/3))` over ℂ. |
| [`ComplexCubeRootQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubeRootQuotient.lean) |  |
| [`ComplexCubeRootSquaredQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubeRootSquaredQuotient.lean) | The square of a cube root over a cube root, over ℂ. |
| [`ComplexCubicBinomialCubeRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubicBinomialCubeRoot.lean) | The antiderivatives of `x / ((a + b x³)^(2/3) (c + d x³))` and `1 / ((a + b x³)^(1/3) (c + d x³))` over ℂ. |
| [`ComplexCubicBinomialCubeRootPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubicBinomialCubeRootPowers.lean) | The antiderivatives of `(a + b x³)^(-1/3)` and `x (a + b x³)^(-2/3)` over ℂ. |
| [`ComplexCubicBinomialLinearFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubicBinomialLinearFractions.lean) | The antiderivatives of linear fractions over cube roots of cubic binomials over ℂ. |
| [`ComplexCubicBinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexCubicBinomialSquareRoot.lean) | Antiderivatives of `x / ((a + b x³) √(c + d x³))` over ℂ. |
| [`ComplexFourthRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexFourthRootQuadratic.lean) | Antiderivatives of `(a + b x²)^(-1/4) (c + d x²)⁻¹` over ℂ. |
| [`ComplexFourthRootQuadraticNumerators.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexFourthRootQuadraticNumerators.lean) | Antiderivatives of `x/((a + b x²)^(1/4) (c + d x²))` and `x²/((a + b x²)^(3/4) (c + d x²))` over ℂ. |
| [`ComplexLinearCubeRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexLinearCubeRootQuadratic.lean) | The antiderivative of `1/((c + d x) (a + b x²)^(1/3))` over ℂ. |
| [`ComplexLinearFourthRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexLinearFourthRootQuadratic.lean) | The listed branch cuts of the antiderivatives of `(a + b x²)^(-1/4)/(c + d x)` and `x (a + b x²)^(-3/4)/(c + d x)`. |
| [`ComplexQuarticBinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexQuarticBinomialSquareRoot.lean) | The listed branch cuts of the antiderivative of `√(a + b x⁴)/(c + d x⁴)`. |
| [`ComplexSquareRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexSquareRoots.lean) | The complex square root at nonnegative real numbers and at small literals. |
| [`ComplexTrigRadicand.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexTrigRadicand.lean) |  |
| [`ConditionWeakening.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConditionWeakening.lean) | Transport calculus proofs to stronger conditions. |
| [`ConjugateBinomialPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConjugateBinomialPowers.lean) | Definedness of a conjugate binomial power. |
| [`ConjugatePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConjugatePowers.lean) | Exponentials of `arctan(w)` and `arctanh(w)` as powers of two conjugate factors. |
| [`ConjugateQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConjugateQuotient.lean) | Quotients of two conjugate factors. |
| [`ConjugateRadicands.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConjugateRadicands.lean) | Radicands `a + b s` and `c + d s` with `b c + a d = 0` and `a² = b²`. |
| [`ConstantAngle.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantAngle.lean) | Radicands with a constant angle. |
| [`ConstantBinomialPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantBinomialPowers.lean) | Constant binomial powers and their zero derivative. |
| [`ConstantFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantFactor.lean) | A factor with one value in front of an integral. |
| [`ConstantFactorSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantFactorSubstitution.lean) | Substitution with a constant factor, or a factor that is constant nearby. |
| [`ConstantMonomialScale.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantMonomialScale.lean) | A constant scale for a monomial with any weight. |
| [`ConstantRemainder.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantRemainder.lean) | Results `C ∫ H₁ + ∫ H₂` with a constant `C` that is written with `x`. |
| [`ConstantsToFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantsToFunctions.lean) | From a constant to a function of `x`. |
| [`CosecantAppellComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CosecantAppellComplex.lean) |  |
| [`CosecantAppellReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CosecantAppellReal.lean) |  |
| [`CosecantReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CosecantReduction.lean) | Reduction formulas with `a + b csc (e + f x)`. |
| [`CosecantRootPair.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CosecantRootPair.lean) | Real differentiation of cosecant and the product identity for its paired affine radicands. |
| [`CotangentAppell.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CotangentAppell.lean) | The cotangent Appell primitive has the same derivative calculation over either field; its real and complex domain checks supply the separate power and cut hypotheses. |
| [`CubeRootConstants.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubeRootConstants.lean) | Cube roots of constants. |
| [`CubeRootCubic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubeRootCubic.lean) |  |
| [`CubeRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubeRootQuadratic.lean) | Differentiating normalized cube roots of quadratic binomials. |
| [`CubeRootQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubeRootQuotient.lean) | Differentiating antiderivatives with a cube root of a quotient. |
| [`CubeRootSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubeRootSubstitution.lean) | A logarithm and two integrals at a cube root. |
| [`CubicBinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubicBinomialSquareRoot.lean) | The slopes in the antiderivatives of `x / ((a + b x³) √(c + d x³))`. |
| [`CubicToBiquadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubicToBiquadratic.lean) | Two Möbius charts from a cubic to a biquadratic radical. |
| [`CutResultLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CutResultLaws.lean) | Rules whose result has a logarithm that the integrand does not have. |
| [`CutResultSeveral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CutResultSeveral.lean) | Rules over ℂ with several integrals in the result, off branch cuts. |
| [`CutThinQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CutThinQuadratic.lean) | The branch cut of `ln (f + g x²)` and `ln (f + g x)`. |
| [`DefinedCondition.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DefinedCondition.lean) | Linear combinations of integrals, with conditions that a value exists. |
| [`DenominatorOf.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DenominatorOf.lean) | Substitutions with the denominator of an expression. |
| [`DepressedCubicFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DepressedCubicFactors.lean) | Linear and quadratic factors of the depressed cubic. |
| [`DerivedSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DerivedSubstitution.lean) | Substitutions with a computed derivative. |
| [`ElementaryDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ElementaryDerivatives.lean) | Derivatives of `a + b x`, `a + b x²`, and of `exp`, `sin`, `cos`, and `ln` of a function, for both domains; where a power is defined near a point; the tactic `deriv_sum` for a sum of products. |
| [`Elliptic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Elliptic.lean) | Lemmas for the rules with `EllipticF` and `EllipticE`. |
| [`EllipticArc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticArc.lean) | `EllipticF` and `EllipticE` at the amplitudes `arcsin (w x)` and `arctan (w x)`. |
| [`EllipticArctan.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticArctan.lean) | Complex elliptic amplitudes built from arctangent. |
| [`EllipticBoundedQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticBoundedQuartic.lean) | Real elliptic primitives between the positive roots of an even quartic. |
| [`EllipticCubic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticCubic.lean) | Elliptic integrals of a cubic `f = a + b x³`, over ℝ and ℂ. |
| [`EllipticExteriorArcsine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticExteriorArcsine.lean) | A real exterior arcsine coordinate for an even quartic. |
| [`EllipticExteriorQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticExteriorQuartic.lean) | The real exterior of a quartic with one positive root in `x²`. |
| [`EllipticExteriorRationalNegativeRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticExteriorRationalNegativeRatio.lean) | Exterior rational quartics with negative quadratic ratio. |
| [`EllipticExteriorRationalQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticExteriorRationalQuartic.lean) | Complex exterior elliptic forms for a rational quartic. |
| [`EllipticExteriorScaledArcsine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticExteriorScaledArcsine.lean) | The scaled arcsine coordinate for exterior quartics, and its weighted primitive. |
| [`EllipticFoldedArctanQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticFoldedArctanQuartic.lean) | A full-domain real angle for the even quartic. |
| [`EllipticFoldedWeightedQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticFoldedWeightedQuartic.lean) | Real elliptic primitive for a weighted positive-leading quartic. |
| [`EllipticLinearArcsineQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticLinearArcsineQuartic.lean) | Linear complex arcsine for a factored even quartic. |
| [`EllipticOctic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticOctic.lean) |  |
| [`EllipticOcticComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticOcticComplex.lean) |  |
| [`EllipticPi.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPi.lean) | `EllipticPi` in proofs of rules, over ℝ. |
| [`EllipticPiComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiComplex.lean) | `EllipticPi` in proofs of rules, over ℂ. |
| [`EllipticPiFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiFactor.lean) | Rules whose result is `K Π(n; arcsin w \| m)` with `w²` a quotient of linear functions of `k`. |
| [`EllipticPiLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiLinear.lean) | Rules with `EllipticPi` and three roots of polynomials, over ℂ. |
| [`EllipticPiLinearRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiLinearRatio.lean) | `√(d + e x)/(√(f + g x) √(a + b x + c x²))` over ℝ. |
| [`EllipticPiQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiQuartic.lean) | Rules with `EllipticPi` and the root of a quartic, over ℂ. |
| [`EllipticPiReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiReal.lean) | Sums of an arctangent and an elliptic integral of the third kind, over ℝ. |
| [`EllipticPositiveSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPositiveSine.lean) | Real elliptic forms through the turning point of a positive sine. |
| [`EllipticRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticRatio.lean) | The amplitude `arcsin √((c + d)(a + b k)/((a + b)(c + d k)))`, over ℝ. |
| [`EllipticReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticReal.lean) | Elliptic integrals over ℝ at a differentiable amplitude. |
| [`EllipticReciprocalQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticReciprocalQuartic.lean) | A real elliptic form on both exterior components of a quartic. |
| [`EllipticRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticRoot.lean) | The square roots in elliptic integrands. |
| [`EllipticRootFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticRootFactors.lean) |  |
| [`EllipticScaledArcsine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticScaledArcsine.lean) | Scaled complex arcsine for a factored even quartic. |
| [`EllipticSextic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticSextic.lean) |  |
| [`EllipticSexticComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticSexticComplex.lean) |  |
| [`EllipticSineWithPole.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticSineWithPole.lean) | Real sine-root forms with an affine pole. |
| [`EllipticSingleArctanQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticSingleArctanQuartic.lean) | Single-arctangent elliptic primitives for factored even quartics. |
| [`EntireHypergeometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EntireHypergeometric.lean) | The entire generalized hypergeometric functions. |
| [`EqualValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EqualValues.lean) | Expressions with equal values wherever they are defined. |
| [`ErrorFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ErrorFunctions.lean) | Error functions, for both domains. |
| [`ErrorIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ErrorIntegrals.lean) | Laws of the error functions and the Fresnel integrals, for both domains. |
| [`EulerShift.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EulerShift.lean) | Euler's substitution `y = d + e x + f √(a + b x + c x²)`. |
| [`EulerShiftCovers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EulerShiftCovers.lean) | Euler's substitution over ℝ where `y` varies. |
| [`EulerSubstitutions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EulerSubstitutions.lean) | The square root of a quadratic polynomial, for Euler's substitutions. |
| [`EvenPolynomialPrimitives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EvenPolynomialPrimitives.lean) | Primitives with an even polynomial and a shifted power. |
| [`EvenPolynomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EvenPolynomials.lean) | A polynomial in `x²`. |
| [`EvenPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EvenPower.lean) | A real power that is positive. |
| [`ExchangedLogarithms.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExchangedLogarithms.lean) | Another term in a logarithm of the integrand. |
| [`ExcludedArguments.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExcludedArguments.lean) | Integral functions of an argument that is not zero. |
| [`ExcludedPoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExcludedPoints.lean) | Rules that leave out points. |
| [`ExpandedFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExpandedFactors.lean) | Rules that expand one factor of the integrand. |
| [`Exponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Exponential.lean) | Exponentials of linear and quadratic functions, and nested powers. |
| [`ExponentialArctanh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialArctanh.lean) | `arctanh(a x)` and `arctanh(1/(a x))` have the derivative `a c/(c + d x²)` for `d = -a² c`. |
| [`ExponentialBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialBase.lean) | Exponentials `F^(q x)` whose exponent is not constant. |
| [`ExponentialDerivativeParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialDerivativeParts.lean) | Integration by parts with an affine exponential weight. |
| [`ExponentialForm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialForm.lean) | Sine and cosine as rational functions of one exponential. |
| [`ExponentialInverseHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialInverseHyperbolic.lean) | The exponential of `arccosh u` and `arcsinh u`. |
| [`ExponentialPowerQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialPowerQuadratic.lean) | Products `(α + β x) (c + d x²)ᵖ exp(n Y)`, where `Y' = k/(c + d x²)`. |
| [`ExponentialRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialRoot.lean) | The substitution `y = F ^ (e (c + d x) / k)`. |
| [`ExponentialRules.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialRules.lean) | Rules for `F ^ q(x)`, with and without a substitution. |
| [`ExpressionAbbreviations.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExpressionAbbreviations.lean) | Short names for expressions that many rules use. |
| [`FactorOfArbitraryFunction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FactorOfArbitraryFunction.lean) | Results `C(x) ∫ H dx` in which `C` contains an arbitrary function. |
| [`FactorReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FactorReduction.lean) | A factor with derivative zero in front of an integral. |
| [`FactorSlope.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FactorSlope.lean) | Locally constant factors of unknown functions. |
| [`FactoredSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FactoredSubstitution.lean) | A quadratic power split into two linear factors. |
| [`FlatSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FlatSubstitution.lean) | Substitution at a point where the new variable has the derivative 0. |
| [`FlattenedAffinePowerDomain.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FlattenedAffinePowerDomain.lean) | The domain of a flattened nested affine power on the complex cut. |
| [`FlattenedReciprocalTrig.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FlattenedReciprocalTrig.lean) | Flattening a nested power of a scaled secant or cosecant. |
| [`FourthRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FourthRootQuadratic.lean) | Fourth roots of quadratic binomials. |
| [`FractionalRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FractionalRoots.lean) | Substitutions with cube and fourth roots. |
| [`FreeFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FreeFactor.lean) | Rules with a free factor `ff[e, f]`, over ℝ. |
| [`GeneralRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/GeneralRoot.lean) | The substitution `y = u ^ (1/k)` for any base `u`. |
| [`GeometricDivision.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/GeometricDivision.lean) | Synthetic division of an integer monomial by a binomial. |
| [`GeometricDivisionExpressions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/GeometricDivisionExpressions.lean) | Explicit Laurent quotient and remainder of a monomial over a binomial. |
| [`HalfAngleDomains.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAngleDomains.lean) | Where the half angles lie. |
| [`HalfAngleIntegralFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAngleIntegralFunctions.lean) | Error functions, Fresnel integrals, and sine and cosine integrals at half angles. |
| [`HalfAnglePairExamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAnglePairExamples.lean) | The half angles of the inverse hyperbolic cosine, the arccosine, and the arcsine. |
| [`HalfAnglePairs.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAnglePairs.lean) | Integrals of powers of a linear expression in an angle, from the sine and cosine of half of it. |
| [`HalfAngleSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAngleSubstitution.lean) | The sine and cosine in terms of a half angle. |
| [`HalfAnglesImaginary.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAnglesImaginary.lean) | Half angles of `arcsinh (c + d x²)` with `c² = -1`. |
| [`HalfIntegerExponentLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfIntegerExponentLaws.lean) | Laws of powers with half an integer in the exponent. |
| [`HalfPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfPower.lean) | The power `x ^ (n/2)` beside `x ^ n`. |
| [`HalfPowerDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfPowerDerivatives.lean) | Derivatives of products with a square root of `a + b sin u`, where `a² = b²`. |
| [`HalfPowerExpansionOnSlit.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfPowerExpansionOnSlit.lean) | Linear expansions in a half power. |
| [`HalfPowerLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfPowerLaws.lean) | The laws of the functions and square roots that half angles use, over the reals and the complex numbers. |
| [`HalfPowerPositiveRange.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfPowerPositiveRange.lean) | Positive intervals for half-power expansions over ℝ. |
| [`HalfRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfRoot.lean) | The substitution `y = √U` where `U + V = 1`. |
| [`HalfShift.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfShift.lean) | The exponents m and m + 1/2. |
| [`HalfShiftInverseWeight.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfShiftInverseWeight.lean) | Half-power shifts of the weight in inverse-function integration by parts. |
| [`HeadFree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HeadFree.lean) | Rules without heads, over ℝ with an open part. |
| [`HurwitzZeta.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HurwitzZeta.lean) | The Hurwitz zeta function `ζ(s, a)` for `Re a > 0`. |
| [`Hyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hyperbolic.lean) | Derivatives of the hyperbolic functions. |
| [`HyperbolicDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HyperbolicDerivatives.lean) | Derivatives of the hyperbolic tangent, cotangent, and inverse tangent. |
| [`HyperbolicDoubleAngle.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HyperbolicDoubleAngle.lean) | Products of powers of hyperbolic functions as powers at the double angle. |
| [`HyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HyperbolicSine.lean) | Reductions for powers of hyperbolic sine and cosine, and corrected rules. |
| [`Hypergeometric2F1.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1.lean) | `₂F₁(a, b; b + 1; z)`, continued to the plane cut along `[1, ∞)`. |
| [`Hypergeometric2F1Calc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Calc.lean) | `Hypergeometric2F1` in rule proofs. |
| [`Hypergeometric2F1Complex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Complex.lean) | Complex hypergeometric factors with a logarithmic derivative. |
| [`Hypergeometric2F1Exp.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Exp.lean) | Exponentials times `₂F₁` for a negative integer exponent. |
| [`Hypergeometric2F1Range.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Range.lean) | `₂F₁` for a binomial, where the exponent may be a natural number. |
| [`Hypergeometric2F1Real.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Real.lean) | `₂F₁` in RUBI's results over ℝ. |
| [`Hypergeometric3F2.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric3F2.lean) | `₃F₂(1, s, s; s + 1/2, s + 1; z)`, continued to the plane cut along `[1, ∞)`. |
| [`Hypergeometric3F2Calc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric3F2Calc.lean) | `₃F₂(1, s, s; s + 1/2, s + 1; z)` in rules, over ℝ and ℂ. |
| [`HypergeometricIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HypergeometricIntegrals.lean) | The entire `pFq` functions in RUBI's integrals. |
| [`HypergeometricPFQ.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HypergeometricPFQ.lean) | `pFq(a; b; z)` with at most as many upper as lower parameters. |
| [`ImaginaryLogarithmFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ImaginaryLogarithmFactor.lean) | Powers of trigonometric functions of `a + b ln x` over ℂ. |
| [`ImaginaryVariable.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ImaginaryVariable.lean) | Rules with the imaginary unit. |
| [`IncompleteGamma.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IncompleteGamma.lean) | The upper incomplete gamma function. |
| [`IncompleteGammaPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IncompleteGammaPowers.lean) | The incomplete gamma function `Γ(s, w)` times a power of `w`: where it is defined, and `hasDerivAt_mul_pow_neg_mul_incompleteGamma`, the derivative of `N(x) w(x)^(-s) Γ(s, w(x))` for `N` proportional to `w^s`. |
| [`IncompleteGammaSeries.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IncompleteGammaSeries.lean) | The upper incomplete gamma function as a series. |
| [`IndependentMagnitudeProduct.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IndependentMagnitudeProduct.lean) | Combine the common part of two exponents on the magnitude of a product. |
| [`IntegerExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerExponents.lean) | From fractional powers to integer exponents. |
| [`IntegerLiterals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerLiterals.lean) | Integer literals read as integers. |
| [`IntegerNewPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerNewPowers.lean) | Integer powers of new bases in an integration rule. |
| [`IntegerPowerProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerPowerProducts.lean) | Integer powers of a product: moving a factor out of the power, and canceling it. |
| [`IntegerPowerShift.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerPowerShift.lean) | Powers with an exponent that is changed by an integer. |
| [`IntegerPowerSteps.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerPowerSteps.lean) | Integer powers with an exponent that is one higher or lower, and their products. |
| [`IntegerPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerPowers.lean) | Integer powers at a base that may be zero: shifts of the exponent on the domain of both sides. |
| [`IntegerValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerValues.lean) | Numbers that are integers, and their sums. |
| [`IntegralCoordinateCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralCoordinateCut.lean) | Integral coordinate powers with other branch cuts retained. |
| [`IntegralCoordinateInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralCoordinateInstances.lean) | Negative-axis witnesses retaining a second cut. |
| [`IntegralCutPointInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralCutPointInstances.lean) | Points covered by integral-order rules but not by their old cuts. |
| [`IntegralFactoredProductInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralFactoredProductInstances.lean) | Witnesses for the two cuts of a factored base. |
| [`IntegralFactoredProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralFactoredProducts.lean) | Integral powers of the factors of a defined power base. |
| [`IntegralFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralFunctions.lean) | Lemmas for the rules with `Si`, `Ci`, `Shi`, `Chi`, and `Ei`. |
| [`IntegralFunctionsAffine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralFunctionsAffine.lean) | `Si`, `Ci`, `Shi`, `Chi`, and `Ei` at an affine argument. |
| [`IntegralHyperbolicLogFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralHyperbolicLogFactors.lean) | Factoring powers of hyperbolic functions of a logarithm. |
| [`IntegralLogHyperbolicDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralLogHyperbolicDerivative.lean) | Hyperbolic combinations insensitive to the logarithm jump. |
| [`IntegralNormalizedFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralNormalizedFactor.lean) | Quotients of proportional bases at integral order. |
| [`IntegralNormalizedFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralNormalizedFactors.lean) | Integral orders of factors of normalized polynomial bases. |
| [`IntegralNormalizedSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralNormalizedSquares.lean) | Squared binomial normalizations at a half-integral order. |
| [`IntegralPowerOrdersAtXCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralPowerOrdersAtXCut.lean) | Product orders on the cut of `x`. |
| [`IntegralPowerQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralPowerQuotient.lean) | Integral orders in a quotient of scaled powers. |
| [`IntegralProductCutInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralProductCutInstances.lean) | Witnesses on the cut of a product of two bases. |
| [`IntegralProductCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralProductCuts.lean) | Integral powers of a product of two defined power bases. |
| [`IntegralProductPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralProductPower.lean) | An integral power of a product of powers. |
| [`IntegralProportionalPowerInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralProportionalPowerInstances.lean) | A point on the cut of a proportional quadratic base. |
| [`IntegralProportionalPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralProportionalPowers.lean) | An integral power of a proportional base. |
| [`IntegralReciprocalBinomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralReciprocalBinomial.lean) | Reciprocal binomial factorization at integral order. |
| [`IntegralReciprocalOrders.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralReciprocalOrders.lean) | Reciprocal substitution at integral orders. |
| [`IntegralReciprocalProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralReciprocalProducts.lean) | Integral powers when two bases have a constant product. |
| [`IntegralRescaledBaseInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralRescaledBaseInstances.lean) | Witnesses for rescaled bases at integral orders. |
| [`IntegralScaleInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralScaleInstances.lean) | Witnesses for scaled powers with an integral order. |
| [`IntegralScaledFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralScaledFactor.lean) | A power of an integral order can be moved between scaled bases. |
| [`IntegralScaledMonomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralScaledMonomial.lean) | Pulling an integral monomial scale out of a power. |
| [`IntegralScaledPolynomialInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralScaledPolynomialInstances.lean) | Sample parameters for scaled polynomial rewritings. |
| [`IntegralScaledReciprocal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralScaledReciprocal.lean) | Integral powers of a reciprocally related pair with the same scale. |
| [`IntegralScaledReciprocalBinomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralScaledReciprocalBinomial.lean) | A scaled reciprocal binomial at integral orders. |
| [`IntegralSquareInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralSquareInstances.lean) | Negative-base witnesses for half-integral square reductions. |
| [`IntegralSquaredBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralSquaredBase.lean) | Definedness of the linear base after completing a square. |
| [`IntegralXOrder.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralXOrder.lean) | Powers of a nonzero coordinate at integral orders. |
| [`InverseAngles.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseAngles.lean) | Multiples of `arctan(tan u)`, `arccos(cos u)`, and `arcsin(sin u)`. |
| [`InverseFunctionPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseFunctionPowers.lean) | Powers in rules with an inverse function over ℝ. |
| [`InverseHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolic.lean) | Inverse hyperbolic functions over ℝ: definitions as logarithms, and derivatives. |
| [`InverseHyperbolicCosine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicCosine.lean) | Inverse hyperbolic cosine: domains, derivatives, and corrected rules. |
| [`InverseHyperbolicSamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSamples.lean) | Sample values for the rules with inverse hyperbolic sine and cosine, and what it means that a rule applies there. |
| [`InverseHyperbolicSecant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSecant.lean) | Substitution by `arccosh(1/u(x))` and `arcsinh(1/u(x))`. |
| [`InverseHyperbolicSecantFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSecantFunctions.lean) | The inverse hyperbolic secant and cosecant of a function. |
| [`InverseHyperbolicSecantParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSecantParts.lean) | Integration by parts with `arccosh(1/w)`. |
| [`InverseHyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSine.lean) | Inverse hyperbolic sine: derivatives, and corrected rules. |
| [`InverseHyperbolicTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicTangent.lean) | Inverse hyperbolic tangent and cotangent: exponentials, derivatives, and corrected rules. |
| [`InverseLinearProductOrders.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseLinearProductOrders.lean) | Combining powers of two linear factors in inverse-function integrands. |
| [`InverseSecantFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSecantFunctions.lean) | The inverse secant and cosecant of a function. |
| [`InverseSecantSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSecantSubstitution.lean) | Substitution by `arccos(1/u(x))` and `arcsin(1/u(x))`. |
| [`InverseSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSine.lean) | Inverse sine and cosine: domains, and corrected rules. |
| [`InverseSineFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSineFunctions.lean) | The inverse sine and cosine of a function over ℝ. |
| [`InverseSinePowerShift.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSinePowerShift.lean) |  |
| [`InverseSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSubstitution.lean) | Substitutions with a known inverse. |
| [`InverseTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangent.lean) | Inverse tangent and cotangent, also of hyperbolic functions, and corrected rules. |
| [`InverseTangentHalfPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangentHalfPowers.lean) | Powers of `cos y` for `y = arctan w`. |
| [`InverseTangentSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangentSubstitution.lean) | One integral at `arctan w` or `arctanh w`. |
| [`InverseTangentValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangentValues.lean) | The sine and cosine of an inverse tangent. |
| [`InverseTrigLinearProductFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTrigLinearProductFactor.lean) | Phase-preserving linear factor transfer for inverse trigonometric integrands. |
| [`InverseTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTrigonometric.lean) | Inverse sine and cosine over ℝ as other inverse functions. |
| [`IsolatedCutPoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IsolatedCutPoints.lean) | Cuts of a base that has no value at some isolated points. |
| [`IsolatedSumZeros.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IsolatedSumZeros.lean) | Isolated zeros of a sum of a cosine and a sine. |
| [`JumpNoAntiderivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/JumpNoAntiderivative.lean) | No antiderivative near a jump. |
| [`LawsWithHeads.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LawsWithHeads.lean) | The laws of logarithms, powers, and inverse functions in an interpretation with heads. (Those of `PowerDerivativeLaws` are in `OSR/FractionalPower/WithExt.lean`.) |
| [`LinearCombination.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombination.lean) | Results that are linear combinations of integrals. |
| [`LinearCombinationArctan.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationArctan.lean) | Linear combinations of integrals: half of an arctangent. |
| [`LinearCombinationFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationFunctions.lean) | Linear combinations of integrals: hyperbolic functions, exponentials, and logarithms. |
| [`LinearCombinationHalves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationHalves.lean) | Powers with half the exponent, and factors of binomials. |
| [`LinearCombinationNear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationNear.lean) | Linear combinations of integrals: isolated zeros. |
| [`LinearCombinationPolynomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationPolynomials.lean) | Linear combinations of integrals: polynomial heads. |
| [`LinearCombinationPowerFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationPowerFactor.lean) | Linear combinations of integrals: a power taken out of a sum. |
| [`LinearCombinationRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationRoots.lean) | Linear combinations of integrals: constant roots and powers. |
| [`LinearCombinationSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationSums.lean) | Linear combinations of integrals: sums over coefficients. |
| [`LinearDenominatorLogCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearDenominatorLogCut.lean) | The cut of `log(2 / (1 + e x / d))`. |
| [`LinearFactorsOfQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearFactorsOfQuadratic.lean) |  |
| [`LinearFourthRootLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearFourthRootLogarithm.lean) | The antiderivative of `1/((d + e x) (a + c x²)^(1/4))` with one logarithm of a quotient. |
| [`LinearFourthRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearFourthRootQuadratic.lean) | The slopes in the antiderivatives of `(a + b x²)^(-1/4)/(c + d x)` and `x (a + b x²)^(-3/4)/(c + d x)`. |
| [`LinearPowerRuleCopies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearPowerRuleCopies.lean) | Copies of rules for products of powers of linear expressions. |
| [`LinearRootArccosh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearRootArccosh.lean) |  |
| [`LinearSplitRules.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearSplitRules.lean) | Integration (RUBI): linear splits into residual integrals. |
| [`LinearSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearSubstitution.lean) | Substitution of a linear expression for the variable. |
| [`LinearWeightedNestedRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearWeightedNestedRoot.lean) | The centered primitive for a linear weight times a nested root. |
| [`LiteralSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LiteralSubstitution.lean) | Rules whose integrand is literally `H[g(x)]`. |
| [`LocalFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocalFactor.lean) | Substitutions with a factor that is constant only near each point. |
| [`LocalSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocalSubstitution.lean) | Substitutions with a factor that is constant only near each point. |
| [`LocallyConstantBases.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantBases.lean) | Locally constant factors with several new bases. |
| [`LocallyConstantExcluded.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantExcluded.lean) | A locally constant factor, away from the zeros of a new denominator. |
| [`LocallyConstantFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantFactor.lean) | Locally constant factors: rules `∫ F = C(x) ∫ H`. |
| [`LocallyConstantMonomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantMonomials.lean) | Powers of `x` with sums of exponents. |
| [`LocallyConstantOffCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantOffCut.lean) | Locally constant factors off a branch cut. |
| [`LocallyConstantPairs.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantPairs.lean) | Two integrals with locally constant factors. |
| [`LocallyConstantPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantPowers.lean) | Locally constant products of powers, from the logarithmic derivatives of the bases. |
| [`LocallyConstantQuotients.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantQuotients.lean) | A power of a square or a product, divided by the powers of its factors. |
| [`LocallyConstantRatios.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantRatios.lean) | A power divided by the power of a constant multiple of its base. |
| [`LocallyConstantScale.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantScale.lean) | Locally constant factors: a constant taken out of a base. |
| [`LocallyConstantSlope.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSlope.lean) | The logarithmic derivative of a product of powers, as an expression. |
| [`LocallyConstantSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSquares.lean) | Factors of perfect squares and of products. |
| [`LocallyConstantSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSubstitution.lean) | Substitutions with a locally constant factor. |
| [`LocallyConstantSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSum.lean) | Results that are a sum of integrals with locally constant factors. |
| [`LocallyConstantSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSums.lean) | A sum of a sine and a cosine is not constant near any point. |
| [`LocallyConstantTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantTrigonometric.lean) | Trigonometric bases vary. |
| [`LocallyInteger.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyInteger.lean) | A function with integer values nearby is constant there. |
| [`LogAbs.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogAbs.lean) | `ln\|v\|` over ℝ. |
| [`LogIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogIntegral.lean) | Lemmas for the rules with `LogIntegral`. |
| [`LogInversePowerOrder.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogInversePowerOrder.lean) | Raise a power of an inverse function in logarithmic integration by parts. |
| [`LogarithmCutValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmCutValues.lean) | Values and derivatives across the branch cut of the logarithm. |
| [`LogarithmDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmDerivatives.lean) | Derivatives over ℝ of `ln \|u\|` for the rules with inverse functions. |
| [`LogarithmFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmFactor.lean) | Factors of the argument of a logarithm. |
| [`LogarithmLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmLinear.lean) | Integration by parts with the logarithm of a linear function. |
| [`LogarithmOverRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmOverRoot.lean) | `1/(ψ (a + b W))` for `W' = w/φ`, where `φ/ψ` is locally constant. |
| [`LogarithmParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmParts.lean) | Integration by parts with a logarithm. |
| [`LogarithmProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmProducts.lean) | Products with logarithms of linear and quadratic functions, and corrected rules. |
| [`LogarithmRatios.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmRatios.lean) | Logarithms of products and quotients of powers of `a + b x` and `c + d x`. |
| [`LogarithmSlopes.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmSlopes.lean) | Slopes of the arguments of the logarithms in sections 7.3.3 and 7.3.4. |
| [`LogarithmSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmSubstitution.lean) | The substitution `y = ln(c x ^ n)`. |
| [`LogarithmWeights.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmWeights.lean) | The substitution `y = ln(c x ^ n)` with a locally constant factor. |
| [`Logarithmic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Logarithmic.lean) | Splitting logarithms, and constant factors of their arguments. |
| [`LogarithmicDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmicDerivative.lean) | Locally constant products of powers. |
| [`MagnitudeHalfShift.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MagnitudeHalfShift.lean) | Shift a half power on the magnitude, keeping the phase. |
| [`MagnitudePowerTransfer.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MagnitudePowerTransfer.lean) | Merge powers on the magnitudes of two factors without multiplying their phases. |
| [`MathlibImports.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MathlibImports.lean) | The Mathlib modules proofs and lemmas import (see scripts/rename_v2/apply.py). |
| [`MiscellaneousAlgebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MiscellaneousAlgebraic.lean) | Small identities for powers and quotients, and the sign of a cubic under a root. |
| [`MiscellaneousHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MiscellaneousHyperbolic.lean) | Weights with powers and logarithms of hyperbolic functions, and corrected rules. |
| [`MiscellaneousTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MiscellaneousTrigonometric.lean) | Integer frequencies, exponential forms of trigonometric functions, and corrected rules. |
| [`MonomialCarry.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialCarry.lean) | Integrands whose parts are monomials in two functions. |
| [`MonomialDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialDerivatives.lean) | Derivatives of an integer power and of the logarithm of a monomial. |
| [`MonomialFactorSlope.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialFactorSlope.lean) |  |
| [`MonomialLogCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialLogCut.lean) | The cut of the logarithm of a scaled monomial. |
| [`MonomialLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialLogarithm.lean) | The laws of `LogarithmicWeightSubstitution.power` with an open part, over ℝ and over ℂ off the cut of the logarithm. |
| [`MonomialMagnitudeReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialMagnitudeReduction.lean) | Extract a constant monomial magnitude without changing the power's phase. |
| [`MonomialOverRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialOverRoot.lean) | Substitution of `x^(n/k) / D^(1/k)`. |
| [`MonomialPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialPower.lean) | Powers of products over ℝ. |
| [`MonomialPowerExtraction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialPowerExtraction.lean) | Extracting a monomial from a complex power. |
| [`MonomialTower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialTower.lean) | Powers of `c x^q`. |
| [`NestedAbsolutePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedAbsolutePowers.lean) | Powers of powers, with absolute values. |
| [`NestedMonomialPrimitive.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedMonomialPrimitive.lean) | Derivatives and primitives of unsplit nested monomial powers. |
| [`NestedQuadraticRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedQuadraticRoots.lean) | Primitives for nested quadratic roots. |
| [`NestedQuadraticRootsComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedQuadraticRootsComplex.lean) | Square-root cuts on the complex nested quadratic domain. |
| [`NestedQuadraticRootsReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedQuadraticRootsReal.lean) | The real primitive at an outer square-root zero. |
| [`NestedQuarticRootSplit.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedQuarticRootSplit.lean) | A branch-preserving split of a square root nested over a quartic. |
| [`NestedTrigMagnitudeReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedTrigMagnitudeReduction.lean) | Extract the magnitude of a scale outside a nested trigonometric power. |
| [`NoCommonDomain.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NoCommonDomain.lean) | Rules whose two sides never both have a real value. |
| [`NoInstance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NoInstance.lean) | Rules with no instance over ℝ. |
| [`NoInstanceVariant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NoInstanceVariant.lean) | Variants of rules with no instance. |
| [`Nonconstant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Nonconstant.lean) | Functions that are not constant near any point. |
| [`NonintegerFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NonintegerFractions.lean) | Fractions that are not integers. |
| [`NonzeroFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NonzeroFactors.lean) | Factors that are not zero by the conditions of a rule. |
| [`NonzeroLinears.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NonzeroLinears.lean) | A linear expression is nonzero where its variable is far from the root. |
| [`NormalizedBinomialPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NormalizedBinomialPower.lean) | Constant scaling of a binomial power. |
| [`OffCutThin.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OffCutThin.lean) | Exclusions over ℝ that contain no interval. |
| [`OffCutWeights.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OffCutWeights.lean) | Rules with a weight, off the branch cut over ℂ. |
| [`OffLogLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OffLogLaws.lean) | What the generic proofs use, in `offLog`. |
| [`OpenSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OpenSubstitution.lean) | Substitutions at a point where the derivative of the inner function is zero. |
| [`OppositeAffineChart.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeAffineChart.lean) | Proof of the opposite chart for a single scaled affine factor. |
| [`OppositeArguments.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeArguments.lean) | Powers of products over ℂ, by the signs of the imaginary parts. |
| [`OppositeBinomialChart.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeBinomialChart.lean) | Opposite charts of binomial powers. |
| [`OppositeFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeFactors.lean) | Two linear factors in the sine whose product is a multiple of the squared cosine. |
| [`OppositeRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeRoots.lean) | `√u √v = √(u v)` for `u = r + g x` and `v = s - (s g/r) x` with `r, s > 0`. |
| [`PalindromicQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PalindromicQuartic.lean) | A quadratic quotient on the square root of a palindromic quartic. |
| [`PartialFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PartialFractions.lean) | Partial fractions for two linear factors with negative integer exponents. |
| [`PerfectSquarePower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PerfectSquarePower.lean) | An integer power of a quadratic with discriminant `0`: if `b ^ 2 = 4 a c` and `c ≠ 0`, then `(a + b x + c x ^ 2) ^ k = c ^ (-k) (b / 2 + c x) ^ (2 k)`. |
| [`Phase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Phase.lean) | `x cos u + y sin u` as one cosine. |
| [`PiecewiseLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PiecewiseLinear.lean) | Rules for piecewise linear functions. |
| [`PiecewiseLinearIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PiecewiseLinearIntegrals.lean) | Rules for piecewise linear functions with two integrals, and powers of a function. |
| [`PiecewiseLinearRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PiecewiseLinearRoots.lean) | Roots of two piecewise linear functions. |
| [`PolyGamma.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyGamma.lean) | The logarithmic gamma function and the polygamma functions of integer order. |
| [`PolyLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLog.lean) | Lemmas for the rules with `PolyLog`. |
| [`PolyLogArcs.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLogArcs.lean) | Polylogarithms of a function of `x`. |
| [`PolyLogArctanh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLogArctanh.lean) | Powers of `a + b arctanh (c x)` over `d + e x`. |
| [`PolyLogShifted.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLogShifted.lean) | Powers of `A` over `d + e x`, for `A' = b c/(1 - c² x²)`. |
| [`PolynomialCoefficients.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialCoefficients.lean) | Polynomials of bounded degree in a rule. |
| [`PolynomialConstantTerm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialConstantTerm.lean) | The constant term and one coefficient of a polynomial, and the quotient by `x²`. |
| [`PolynomialDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialDerivative.lean) | The derivative of a polynomial, and polynomials in `xⁿ`. |
| [`PolynomialDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialDerivatives.lean) | Values and derivatives of linear and quadratic polynomials. |
| [`PolynomialDivisionValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialDivisionValues.lean) | Quotient and remainder as polynomials. |
| [`PolynomialEvenDivision.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialEvenDivision.lean) | Division of a polynomial in `x²` by `a + b x² + c x⁴`. |
| [`PolynomialExpansion.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialExpansion.lean) | Rules that multiply out or divide polynomials. |
| [`PolynomialFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialFactors.lean) | Powers of the factors of a polynomial. |
| [`PolynomialHead.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialHead.lean) | Rules with a polynomial `Pq` whose only head is `PolyQ`. |
| [`PolynomialReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialReduction.lean) | Reduction formulas with the quotient and the remainder of a polynomial. |
| [`PolynomialSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolynomialSums.lean) | Sums over the coefficients of a polynomial. |
| [`PositiveFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositiveFactor.lean) | A constant factor inside a power. |
| [`PositivePoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositivePoints.lean) | Points `x > 0` where sums of real powers have a value. |
| [`PositivePointsOfFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositivePointsOfFunctions.lean) | Points `x > 0` where `(a + b F(c + d x^n))^p` has a value. |
| [`PositivePointsOfInverseFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositivePointsOfInverseFunctions.lean) | Points `x > 0` where a power of `a + b F(c x^n)` has a value, for a logarithm or an inverse function `F`. |
| [`PositivePointsOfPowerSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositivePointsOfPowerSums.lean) | Points `x > 0` where a real power of `a x^j + b x^k` has a value. |
| [`PositivePointsOfProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositivePointsOfProducts.lean) | Points `x > 0` where a product of real powers of sums has a value. |
| [`PositivePointsOfQuotientsAndRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositivePointsOfQuotientsAndRoots.lean) | Points `x > 0` where a power of a quotient or the reciprocal of a sum with a root has a value. |
| [`PowerBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerBase.lean) | The base of a power with a nonconstant exponent. |
| [`PowerIdentities.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerIdentities.lean) | Identities of powers with principal values. |
| [`PowerOfPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerOfPower.lean) | When `(x^k)^s = x^(k s)`. |
| [`PowerSplit.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerSplit.lean) | Powers of products: a positive factor, and `1 - z ^ 2`. |
| [`PowerSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerSubstitution.lean) | Reciprocal substitutions, square roots of powers, and integer multiples in exponentials. |
| [`PowerSuccSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerSuccSubstitution.lean) | The substitution `y = x ^ (m + 1)`. |
| [`PowerVariable.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerVariable.lean) | The substitution `y = x^n` for every exponent. |
| [`PowerWeight.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerWeight.lean) | Substitutions `y = c x ^ n` and `y = ln (c x ^ n)`. |
| [`PowerWeights.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerWeights.lean) | Powers of a power. |
| [`PowersAsBinomialSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersAsBinomialSums.lean) | Rules that multiply out powers of a sum whose terms have any exponents. |
| [`PowersAsExponentialSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersAsExponentialSums.lean) | Rules that write powers of trigonometric functions as sums of exponentials. |
| [`PowersAsExponentials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersAsExponentials.lean) | Powers of the extension as exponentials, at a positive real base and off the branch cut. |
| [`PowersAsMultipleAngleSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersAsMultipleAngleSums.lean) | Rules that write powers of sines and cosines as sums of cosines of multiple angles. |
| [`PowersOfFunctionsOutOfSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersOfFunctionsOutOfSums.lean) | Moving a power of a function out of a sum, for every exponent. |
| [`PowersOfSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersOfSquares.lean) | Integer powers of products of squares. |
| [`PowersOfXOutOfSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersOfXOutOfSums.lean) | Moving a power of `x` out of a sum, for every exponent. |
| [`ProductsOfRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ProductsOfRoots.lean) | Powers of a product of two square roots. |
| [`ProportionalAffinePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ProportionalAffinePowers.lean) | Move a power across two proportional affine bases without switching branches. |
| [`ProportionalFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ProportionalFactors.lean) | Powers of factors that are proportional, conjugate, or scaled. |
| [`Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Provenance.lean) | Source records of the rules that the proof modules state themselves. |
| [`QuadraticBinomialPoleSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticBinomialPoleSums.lean) | Negative integer powers of a quadratic binomial with distinct roots. |
| [`QuadraticBinomialReductionCopies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticBinomialReductionCopies.lean) | Copies of the two reductions of powers of quadratic binomials that several sections use. |
| [`QuadraticBinomialRuleCopies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticBinomialRuleCopies.lean) | Copies of rules for powers of quadratic binomials. |
| [`QuadraticCubeRootLinearFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticCubeRootLinearFractions.lean) |  |
| [`QuadraticFractionExpansion.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticFractionExpansion.lean) | Explicit partial fractions of a weighted linear numerator over a quadratic. |
| [`QuadraticHypergeometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticHypergeometric.lean) |  |
| [`QuadraticPartialFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticPartialFractions.lean) | Partial fractions over the roots of a quadratic. |
| [`QuadraticPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticPowers.lean) | Powers of a quadratic trinomial, and a trinomial that is a square. |
| [`QuadraticRadicands.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticRadicands.lean) | Where the radicands of square roots of trinomials are positive. |
| [`QuadraticRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticRoot.lean) | A root of `a + b x + c x ^ 2` over ℝ. |
| [`QuadraticRootQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticRootQuotient.lean) | `w = (b + 2 c v)/(2 √(s c) √T)` for `T = a + b v + c v²` and `s = ±1`. |
| [`QuadraticRuleCopies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticRuleCopies.lean) | Copies of rules for powers of quadratic trinomials. |
| [`QuarterTurn.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarterTurn.lean) | `a + b sin r` as a square of a sine, for `a ^ 2 = b ^ 2`. |
| [`QuarticBinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticBinomialSquareRoot.lean) | The antiderivative of `√(a + b x⁴)/(c + d x⁴)` for `b c + a d = 0`. |
| [`QuarticExpansionShifts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticExpansionShifts.lean) | A downward integral shift and witnesses for quartic expansions. |
| [`QuarticLogarithmAlgebra.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticLogarithmAlgebra.lean) | Algebra of the normalized quartic logarithm. |
| [`QuarticLogarithmComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticLogarithmComplex.lean) | The two complex logarithm charts of the normalized quartic. |
| [`QuarticLogarithmReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticLogarithmReal.lean) | The real logarithm and the two arctangent charts of the normalized quartic. |
| [`QuarticOrderExpansion.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticOrderExpansion.lean) | Fourth-power partial fractions without an order restriction. |
| [`QuarticPolynomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticPolynomials.lean) | The value of a polynomial with degree at most 4. |
| [`QuarticPositive.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticPositive.lean) |  |
| [`QuarticRational.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticRational.lean) | Real primitive of a normalized quartic-over-sextic rational function. |
| [`QuarticRationalCharts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticRationalCharts.lean) | Rational quartic numerators from a cubic and a quadratic. |
| [`QuarticRegularLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticRegularLogarithm.lean) | A logarithm and elliptic integrals without a pole between the zeros of `d + e x²`, over ℝ. |
| [`QuarticRootFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticRootFactors.lean) |  |
| [`QuarticRootPrimitives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticRootPrimitives.lean) | Differentiating a numerator divided by the square root of a quartic. |
| [`QuarticRuleCopies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticRuleCopies.lean) | Copies of rules for powers of quartic trinomials. |
| [`QuarticSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticSubstitution.lean) | The substitution of the variable over the root of a quartic binomial. |
| [`QuarticTrinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarticTrinomialSquareRoot.lean) | The antiderivative of `√(a + b x² + c x⁴)/(d + e x⁴)` for `c d + a e = 0`. |
| [`QuotientByRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientByRoot.lean) | Substitution of `x / D^(1/n)`. |
| [`QuotientByRootForEveryExponent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientByRootForEveryExponent.lean) | The substitution `y = x/(a + b x^n)^(1/n)` for every exponent `n`. |
| [`QuotientByRootOverBinomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientByRootOverBinomial.lean) | `(a + b x^n)^p/(c + d x^n)` with `y = x/(a + b x^n)^(1/n)` for every exponent `n`. |
| [`QuotientBySquareRootAlgebra.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientBySquareRootAlgebra.lean) | The algebra of substitutions `y = N/√D`. |
| [`QuotientOfRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientOfRoots.lean) | The substitution `y = x^(n/k)/(a + b x^n)^(1/k)` for every exponent `n`. |
| [`QuotientRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientRoot.lean) | Roots of a quotient of linear terms. |
| [`QuotientWeight.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientWeight.lean) | The substitution `y = x ^ n / (a + b x ^ n)` over ℝ. |
| [`RationalHalfAngle.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RationalHalfAngle.lean) | Rational half-angle substitutions. |
| [`RayIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RayIntegral.lean) | The solution of `z F' + B F = B f` that is regular at `0`. |
| [`RePolyLogArctanh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RePolyLogArctanh.lean) | Powers of `a + b arctanh (c x)` over `d + e x`, over ℝ on both sides of the cut. |
| [`RePolyLogLimit.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RePolyLogLimit.lean) | `re_polylog` is the real part of the polylogarithm on its branch cut. |
| [`ReadsDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReadsDerivative.lean) | The predicates "agree" and "differentiable", and the derivative of an unknown function of `x`: what a rule with these heads means in an interpretation. |
| [`RealBinomialFunctionFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealBinomialFunctionFractions.lean) | Real partial fractions in an arbitrary function. |
| [`RealCosecantEllipticCharts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealCosecantEllipticCharts.lean) | Real elliptic charts for the even quartic `(1-y²)(A+B y²)`, and the half-angle coordinate used for cosecant rules. |
| [`RealCubicBinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealCubicBinomialSquareRoot.lean) | Antiderivatives of `x / ((a + b x³) √(c + d x³))` over ℝ. |
| [`RealDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealDerivatives.lean) | Strict derivatives of real functions used by the symbolic derivative. |
| [`RealDistributedPowerFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealDistributedPowerFactors.lean) | Move a reciprocal factor between two real powers. |
| [`RealInverseAngleLogParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealInverseAngleLogParts.lean) | Integration by parts with an inverse angle and a logarithmic kernel. |
| [`RealLinePowerLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealLinePowerLaws.lean) | Laws of powers for a base that is a positive real number. |
| [`RealLinearFourthRootQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealLinearFourthRootQuadratic.lean) | Real antiderivatives of `(a + b x²)^(-1/4)/(c + d x)` and `x (a + b x²)^(-3/4)/(c + d x)`. |
| [`RealLogarithmicIntegralParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealLogarithmicIntegralParts.lean) | Integrate a scaled head times `1/x` using `log \|x\|`. |
| [`RealNestedAffinePower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealNestedAffinePower.lean) | Nested powers of a scaled trigonometric base with an affine weight. |
| [`RealNestedPowerReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealNestedPowerReduction.lean) | Real nested powers under an integral. |
| [`RealPairedAffinePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealPairedAffinePowers.lean) | Combining the common exponent of two opposite affine factors. |
| [`RealPowerFactorReplacement.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealPowerFactorReplacement.lean) | Replace a real power by a positive factor on its source domain. |
| [`RealPowerValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealPowerValues.lean) | Where real powers and roots are defined, and their values. |
| [`RealPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealPowers.lean) | Real powers of powers with arbitrary bases. |
| [`RealQuarticBinomialSquareRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealQuarticBinomialSquareRoot.lean) | The real antiderivative of `√(a + b x⁴)/(c + d x⁴)`. |
| [`RealReciprocalTrigFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealReciprocalTrigFactors.lean) | Remove a scale or a reciprocal trigonometric function from a real power. |
| [`RealRootOfUnitySums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealRootOfUnitySums.lean) | Real-valued binomial partial fractions. |
| [`RealRootSigns.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealRootSigns.lean) | Square roots and powers over ℝ where the sign of a constant factor matters. |
| [`RealRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealRule.lean) | Substitution rules over ℝ, one point at a time. |
| [`RealScaledPowerReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealScaledPowerReduction.lean) | Pull a scale out of a power over the entire real source domain. |
| [`RealSineTangentFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealSineTangentFactors.lean) | Combine real sine and tangent powers without sign guards. |
| [`RealSumPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealSumPowers.lean) | Powers of two factors with a real sum. |
| [`RealTangentBasis.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealTangentBasis.lean) | Expand a linear tangent factor in the real basis `1, tan θ`. |
| [`RealTrigProductPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealTrigProductPowers.lean) | Real powers of two trigonometric monomials. |
| [`RealTrigReciprocalDistribution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealTrigReciprocalDistribution.lean) | Redistribute paired sine–cosecant and tangent–cotangent powers. |
| [`RealTrigRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealTrigRule.lean) | Substitutions with a factor `√(cos² w) / cos w`, over ℝ. |
| [`ReciprocalAffine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalAffine.lean) | Rewriting with the reciprocal of a linear expression. |
| [`ReciprocalAffineHypergeometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalAffineHypergeometric.lean) | A quadratic power after taking the reciprocal of the affine factor. |
| [`ReciprocalAffineRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalAffineRule.lean) | Reciprocal affine chart for Rubi's linear times quadratic powers. |
| [`ReciprocalCutInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalCutInstances.lean) | Witnesses on the cut of reciprocal powers. |
| [`ReciprocalExponent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalExponent.lean) | The substitution `y = x ^ n` where `1/n` is an integer. |
| [`ReciprocalLocalFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalLocalFactor.lean) | The substitution `y = 1/x` with a factor that is constant only near each point. |
| [`ReciprocalOfLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalOfLinear.lean) | The substitution `y = 1/(d + e x)`. |
| [`ReciprocalPowerAcrossCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalPowerAcrossCut.lean) | Reciprocal powers on the whole source domain. |
| [`ReciprocalPowerFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalPowerFactor.lean) | The factor `d^k / x^k` of `(c + d / x)^k`. |
| [`ReciprocalPowerNormalization.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalPowerNormalization.lean) | Normalizing a binomial by its monomial term. |
| [`ReciprocalPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalPowers.lean) | The substitution `y = 1/x` in products of powers. |
| [`ReciprocalQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalQuadratic.lean) | The substitution `y = 1/x` in powers of `d + e x²`. |
| [`ReciprocalQuadraticOrders.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalQuadraticOrders.lean) | Quadratic powers under reciprocal substitution without order tests. |
| [`ReciprocalQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalQuartic.lean) | Reciprocal quartic with the odd centered coefficient zero. |
| [`ReciprocalRootBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalRootBase.lean) | `x` as `1/(b y^k)`. |
| [`ReciprocalRootPolynomial.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalRootPolynomial.lean) | Substitution of `1/(b x)^(1/k)` in a polynomial. |
| [`ReciprocalRootSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalRootSubstitution.lean) | Substitution of `1/(b x)^(1/k)`. |
| [`ReciprocalRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalRoots.lean) | Square roots in the derivatives of inverse functions of `1/w`. |
| [`ReciprocalSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalSubstitution.lean) | The substitution `y = 1/x`. |
| [`ReciprocalTrigCutInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalTrigCutInstances.lean) | A common witness for reciprocal trigonometric cuts. |
| [`ReductionDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionDerivative.lean) | Reduction formulas with the derivative of an arbitrary function. |
| [`ReductionExponent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionExponent.lean) | Bases of exponents that are linear or quadratic in the variable. |
| [`ReductionFormula.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionFormula.lean) | Results with boundary terms and integrals. |
| [`ReductionGivenDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionGivenDerivative.lean) | Reductions `A + C ∫ H dx` with given derivatives. |
| [`ReductionRules.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionRules.lean) | Reductions with one integral, and expansions of a linear factor. |
| [`ReductionScale.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionScale.lean) | Constant factors and endpoints in reduction formulas. |
| [`ReductionTwoIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionTwoIntegrals.lean) | Results with a boundary term, locally constant factors, and up to two integrals. |
| [`ReductionWithSimpleZeros.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionWithSimpleZeros.lean) | Reductions with a finite zero exclusion and no cut. |
| [`ResidualIntegrandValue.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ResidualIntegrandValue.lean) | Comparing the values in a rule that takes a factor out of an integral. |
| [`RetainedComplexCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RetainedComplexCuts.lean) | Extending a reduction while retaining other cuts. |
| [`RewrittenFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RewrittenFunctions.lean) | Rules that write a function in the integrand differently. |
| [`RewrittenIntegrand.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RewrittenIntegrand.lean) | Rules that rewrite the integrand. |
| [`RootLeaves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootLeaves.lean) | More subexpressions for the substitution `y = u ^ (1/k)`. |
| [`RootOfUnitySums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootOfUnitySums.lean) | Partial fractions of `1 / (1 - y^N)` over the roots of unity. |
| [`RootOverLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootOverLinear.lean) | The square root of a quadratic over a multiple of the variable. |
| [`RootQuadraticReadings.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootQuadraticReadings.lean) | Reading rules with cube roots and fourth roots of a quadratic binomial. |
| [`RootQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootQuotient.lean) | The substitution `y = √N/√D` with square roots in front of the new integral. |
| [`RootSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootSubstitution.lean) | The substitution `y = u ^ (1/k)`. |
| [`RootsOfMonomialPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootsOfMonomialPowers.lean) | The substitution of a root of `(c x^q)^n`, and of `x^(1/k)`. |
| [`RootsOfMonomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootsOfMonomials.lean) | The substitution of a root of `c x^q`. |
| [`RootsOfQuadratics.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootsOfQuadratics.lean) | Derivatives and factors of square roots of quadratics. |
| [`RootsOfRealSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootsOfRealSum.lean) | The product of two square roots whose arguments have a real sum. |
| [`RubiProvenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RubiProvenance.lean) | Shared source information for the strengthened RUBI variants. |
| [`RuleApplicability.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RuleApplicability.lean) | That a rule applies at a point. |
| [`SampleValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SampleValues.lean) | Sample assignments, and values of functions at them. |
| [`ScalarMultiplePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScalarMultiplePowers.lean) |  |
| [`ScaledBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledBase.lean) | Powers of a positive multiple. |
| [`ScaledConjugatePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledConjugatePowers.lean) | Powers of a constant multiple of one conjugate factor. |
| [`ScaledIntegerPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledIntegerPowers.lean) | `(b G^N)^p` as a constant times `(G / φ)^(N p)`. |
| [`ScaledPolynomialCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledPolynomialCuts.lean) | Cuts of a scaled monomial plus a constant. |
| [`ScaledRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledRoot.lean) | Powers of `x` in terms of a root of `c x`, over ℝ. |
| [`ScaledRootRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledRootRatio.lean) |  |
| [`ScaledXCutInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledXCutInstances.lean) | Witnesses on the cut of a scaled power. |
| [`ScaledXPowersAcrossCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledXPowersAcrossCut.lean) | Scaled powers across the complex cut of `x`. |
| [`Secant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Secant.lean) | Secant and cosecant: signs under roots, where cotangent is defined, and corrected rules. |
| [`SegmentPrimitive.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SegmentPrimitive.lean) | Primitives along segments from the origin. |
| [`SeparatePowerMagnitude.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SeparatePowerMagnitude.lean) | Move a constant magnitude out of a power without changing its phase. |
| [`SharedIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SharedIntegrals.lean) | Integration by parts with an integral in the next integrand. |
| [`SharedTwoIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SharedTwoIntegrals.lean) | Integration by parts where the second integrand contains the first integral. |
| [`ShiftedPowerProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ShiftedPowerProducts.lean) | Derivatives of products of shifted powers. |
| [`ShiftedRootQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ShiftedRootQuotient.lean) | The square root of `2 y / (1 + y)`. |
| [`SignCalc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SignCalc.lean) | Signs, for both domains. |
| [`SignedSquareCoordinate.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SignedSquareCoordinate.lean) | Signed square-root coordinates over the full nonzero real line. |
| [`SignedSquareSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SignedSquareSubstitution.lean) | The real change of variable `y = x²` on either half-line. |
| [`Sine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Sine.lean) | Sine and cosine: weights, reductions, half-angle coordinates, and corrected rules. |
| [`SineConstantCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SineConstantCuts.lean) | Constant sine radicands and branch-cut thinness. |
| [`SlitCoefficient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlitCoefficient.lean) | Square roots of a coefficient that need not be positive. |
| [`SlitPlaneFromDefined.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlitPlaneFromDefined.lean) | A function whose root is defined nearby stays off the branch cut. |
| [`SlitRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlitRoots.lean) | Square roots of products and quotients of slit-plane numbers. |
| [`SlopeIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlopeIntegral.lean) | `∫₀^z (f t - f 0) / t dt`. |
| [`SqrtRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SqrtRatio.lean) | Functions of `√(1 + u) / √(1 - u)`, over ℂ. |
| [`SqrtRatioCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SqrtRatioCut.lean) | `y = √(1 + u)/√(1 - u)` over ℂ off the branch cuts. |
| [`SquareRadicand.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SquareRadicand.lean) | A radicand that is a constant times a square. |
| [`SquareRootCalc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SquareRootCalc.lean) | Square roots, for both domains. |
| [`SquareRootRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SquareRootRatio.lean) | The factor `√(s u²)/u` in front of a new integral. |
| [`SquareRootSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SquareRootSubstitution.lean) | Substitution of a square root, or of a quotient by one. |
| [`Statements.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Statements.lean) | Expression abbreviations and source records used in rule statements. |
| [`SubstitutionBoundaryTerm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionBoundaryTerm.lean) | A substitution with a boundary term, and powers of a square root. |
| [`SubstitutionByParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionByParts.lean) | A substitution with an additional term in the result. |
| [`SubstitutionDomain.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionDomain.lean) | Substitution rules whose substitution may have the derivative 0. |
| [`SubstitutionInIntegralSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionInIntegralSums.lean) | Substitution in a sum of integrals. |
| [`SubstitutionOpenMap.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionOpenMap.lean) | Substitutions with an open map. |
| [`SubstitutionPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionPowers.lean) | Substitutions `y = y(x)` in powers of an unknown function. |
| [`SubstitutionRange.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionRange.lean) | The exact range of a rule that substitutes `y = x ^ n / (a + b x ^ n)`. |
| [`SubstitutionRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionRule.lean) | Substitution rules, proved pointwise. |
| [`SubstitutionValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionValues.lean) | Substitutions with a factor whose value is constant near each point. |
| [`SummandsAndFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SummandsAndFactors.lean) | The summands and factors of an expression. |
| [`SymbolicExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SymbolicExponents.lean) | Powers of x as new variables, with symbolic exponents. |
| [`Syntax.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Syntax.lean) | Tactic abbreviations shared by hand-written proofs. |
| [`TanCarry.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TanCarry.lean) | Integrands of sin and cos with `y = tan(φ) / δ` or `y = cot(φ) / δ`. |
| [`Tangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Tangent.lean) | Tangent and cotangent: linear arguments, sample values, and corrected rules. |
| [`ThreeAffineHypergeometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeAffineHypergeometric.lean) | Complex three-affine hypergeometric chart. |
| [`ThreeHalfPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeHalfPower.lean) | The power with the exponent 3/2. |
| [`ThreeHalves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeHalves.lean) | Three halves is not an integer. |
| [`ThreeIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeIntegrals.lean) | Integration by parts with three integrals. |
| [`ThreeLogarithms.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeLogarithms.lean) | `arccosh(1/(c x))/(d + e x)` and `arcsinh(1/(c x))/(d + e x)`. |
| [`ThreeQuarterPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeQuarterPowers.lean) | The powers `3/4` in a reading rule. |
| [`TrigCarry.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigCarry.lean) | Integrands of sin and cos with `y = γ T(a + k x)`. |
| [`TrigExcluded.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigExcluded.lean) | An unknown function of sin, cos, or cosh, away from the zeros of the derivative. |
| [`TrigReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigReduction.lean) | Rules for the trigonometric functions. |
| [`TrigSquareCutInstances.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigSquareCutInstances.lean) | Samples on the cut of a completed trigonometric square. |
| [`TrigSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigSubstitution.lean) | Substitutions `y = T(a + k x) / δ` for a trigonometric or hyperbolic function `T`. |
| [`TrigUnknown.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigUnknown.lean) | An unknown function of a trigonometric or hyperbolic function. |
| [`Trigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Trigonometric.lean) | Derivatives of the trigonometric functions, sample values, and rules with constant residual integrals. |
| [`TrigonometricRadicands.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigonometricRadicands.lean) | Square roots of `a + b sin (c + d x)` near a point, for both domains. |
| [`TrigonometricValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigonometricValues.lean) | Sines and cosines at small literals over ℂ as real values, and signs of values at 1. |
| [`TrinomialDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrinomialDerivatives.lean) | Derivatives of powers of trinomials. |
| [`TrinomialSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrinomialSums.lean) | The two sums of the reduction for `P(x) (a + b xⁿ + c x²ⁿ)ᵖ`. |
| [`TrinomialSupport.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrinomialSupport.lean) | Support for the trinomial proofs of section 1.2.3, with their global `simp` lemmas. |
| [`TwoIntegralExpansion.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TwoIntegralExpansion.lean) | Expansion of an integral into two. |
| [`TwoLinearFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TwoLinearFactors.lean) | Partial fractions for two different linear factors. |
| [`TwoLocalFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TwoLocalFactors.lean) | Two integrals with factors that are constant near each point. |
| [`UndefinedResults.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/UndefinedResults.lean) | A rule fails where its result is undefined. |
| [`UniqueSquareRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/UniqueSquareRoots.lean) | The square root of a complex number with a positive real part. |
| [`VariableExcludedPoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/VariableExcludedPoints.lean) | The points where the variable has a given value are isolated. |
| [`VariesQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/VariesQuadratic.lean) | A quadratic polynomial of a function that varies. |
| [`VariesTrigonometricSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/VariesTrigonometricSquares.lean) | Squares of trigonometric functions vary. |
| [`WeakerConditions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeakerConditions.lean) | A rule follows from a rule with the same statement and weaker conditions. |
| [`WeightedArccosh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedArccosh.lean) | Integration by parts for `x^m Z(x)^p (a + b arccosh(c x))^n`. |
| [`WeightedCosecantAppell.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedCosecantAppell.lean) |  |
| [`WeightedIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedIntegral.lean) | Results with a locally constant weight. |
| [`WeightedInverseFunction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedInverseFunction.lean) | Integration by parts for `(f x)^m (d + e x²)^p W^n`. |
| [`WeightedInverseFunctionFree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedInverseFunctionFree.lean) | Integration by parts for `x^k (d + e x²)^p W^n` without a general power of `x`. |
| [`WeightedPartialFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedPartialFractions.lean) |  |
| [`WeightedPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedPower.lean) | Derivatives of `(d + e x²) ^ p (a + b arcsin (c x)) ^ n` and its relatives. |
| [`WeightedRecurrence.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedRecurrence.lean) | Rewriting by a recurrence with weights. |
| [`WeightedScaleMagnitude.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedScaleMagnitude.lean) | Extract a constant scale from a weighted power. |
| [`WithoutHeads.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WithoutHeads.lean) | Rules without heads, over ℝ and ℂ, with an open part. |
| [`ZeroOrderArctangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ZeroOrderArctangent.lean) | Zero-order inverse tangent factors and their test points. |
| [`ZeroOrderLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ZeroOrderLogarithm.lean) | Real powers in a constant logarithm argument. |
| [`ZeroPolynomialCoefficients.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ZeroPolynomialCoefficients.lean) | Dropping zero-coefficient terms before manipulating powers. |

## Lemmas of a section or a chapter

| File | About |
|---|---|
| [`Chapter01/Section01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01/Lemmas.lean) | Section 1: numbers that are not integers, points off the branch cut, and records of the source of older rules. |
| [`Chapter01/Section01_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01/Lemmas.lean) | Section 1.1: a point on the branch cut, and a half that is not an integer. |
| [`Chapter01/Section01_01_01_01/Lemmas/PowerLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_01_01/Lemmas/PowerLaws.lean) | Section 1.1.1.1: the laws of the real and the complex powers. |
| [`Chapter01/Section01_01_01_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_01_01/Lemmas.lean) | Section 1.1.1.1: a number near -1 has its square off the branch cut. |
| [`Chapter01/Section01_01_01_01/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_01_01/RuleLemmas.lean) | Section 1.1.1.1, about the statements of its rules: the power rule. |
| [`Chapter01/Section01_01_01_03/Lemmas/ConditionsForLoweringExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_01_03/Lemmas/ConditionsForLoweringExponents.lean) | Section 1.1.1.3: the conditions of the rules that lower an exponent. |
| [`Chapter01/Section01_01_01_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_01_03/Lemmas.lean) | Section 1.1.1.3: a rule for three powers that lowers the exponent of the middle one. |
| [`Chapter01/Section01_01_01_03/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_01_03/RuleLemmas.lean) | Section 1.1.1.3, about the statements of its rules: the proof of list rule 30, which splits the integral in two. |
| [`Chapter01/Section01_01_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_02/Lemmas.lean) | Section 1.1.2: signs of an exponent, and squares near 1. |
| [`Chapter01/Section01_01_02_01/Lemmas/IntegerExponentFromDomain.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_02_01/Lemmas/IntegerExponentFromDomain.lean) | Section 1.1.2.1: if the integrand is defined near a point, its exponent is an integer. |
| [`Chapter01/Section01_01_02_01/Lemmas/ReciprocalSquare.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_02_01/Lemmas/ReciprocalSquare.lean) | `1/(a + b x²)` and powers of `a + b x²`. |
| [`Chapter01/Section01_01_02_03/Lemmas/CubeRootQuadraticArctanhForm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_02_03/Lemmas/CubeRootQuadraticArctanhForm.lean) | `1/((a + b x²)^(1/3) (c + d x²))` with `b c = -3 a d` and `b/a > 0`. |
| [`Chapter01/Section01_01_02_04/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_02_04/RuleLemmas.lean) | Section 1.1.2.4, about the statements of its rules: where the results of rules 2 and 3 are undefined. |
| [`Chapter01/Section01_01_02_09/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_02_09/Lemmas.lean) | Section 1.1.2.9: a power shifted by one half, as a root. |
| [`Chapter01/Section01_01_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03/Lemmas.lean) | Section 1.1.3: exponents of `x` with the sign changed. |
| [`Chapter01/Section01_01_03_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_02/Lemmas.lean) | Section 1.1.3.2: `1 - x⁴` is positive near 0. |
| [`Chapter01/Section01_01_03_03/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_03/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter01/Section01_01_03_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_03/Lemmas.lean) | Section 1.1.3.3: where a product of two powers is defined. |
| [`Chapter01/Section01_01_03_04/Lemmas/CubicSquareRootAwayFromBranchCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_04/Lemmas/CubicSquareRootAwayFromBranchCuts.lean) | `x/((a + b x³) √(c + d x³))` with `a d = 4 b c` over ℂ. |
| [`Chapter01/Section01_01_03_04/Lemmas/CubicSquareRootLogarithms.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_04/Lemmas/CubicSquareRootLogarithms.lean) | `x/((a + b x³) √(c + d x³))` over ℝ with real logarithms. |
| [`Chapter01/Section01_01_03_04/Lemmas/ReductionConditions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_04/Lemmas/ReductionConditions.lean) | Section 1.1.3.4: conditions that two reductions have in common. |
| [`Chapter01/Section01_01_03_04/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_04/Lemmas.lean) | Section 1.1.3.4: a sum of exponents in `x^m (a + b x^n)^p (c + d x^n)^q`. |
| [`Chapter01/Section01_01_03_05/Lemmas/BinomialFactorReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_05/Lemmas/BinomialFactorReduction.lean) | Section 1.1.3.5: a reduction with a binomial factor and a linear remainder. |
| [`Chapter01/Section01_01_03_05/Lemmas/ComplexIntegerExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_05/Lemmas/ComplexIntegerExponents.lean) | Section 1.1.3.5: the exponents `k + 1` and `k - 1` over the complex numbers. |
| [`Chapter01/Section01_01_03_06/Lemmas/PowersMinusOne.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_06/Lemmas/PowersMinusOne.lean) | Section 1.1.3.6: `x ^ (n - 1) * x = x ^ n` for integers `n`. |
| [`Chapter01/Section01_01_03_06/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_01_03_06/Lemmas.lean) | Section 1.1.3.6: sums and differences of integer exponents. |
| [`Chapter01/Section01_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02/Lemmas.lean) | Section 1.2: points near -1, and powers of conjugate factors. |
| [`Chapter01/Section01_02_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01/Lemmas.lean) | Section 1.2.1: the derivative of a quadratic, and the quotient that substitutes for it. |
| [`Chapter01/Section01_02_01_01/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_01/RuleLemmas.lean) | Section 1.2.1.1, about the statements of its rules: what a defined result of rule 1 implies. |
| [`Chapter01/Section01_02_01_02/Lemmas/SourceSection.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_02/Lemmas/SourceSection.lean) | Section 1.2.1.2: the name of the list of RUBI rules that its rules come from. |
| [`Chapter01/Section01_02_01_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_02/Lemmas.lean) | Section 1.2.1.2: raising the power of a quadratic, splitting its root, and order conditions. |
| [`Chapter01/Section01_02_01_02/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_02/RuleLemmas.lean) | Section 1.2.1.2, about the statements of its rules: a quadratic that the conditions of rule 1 make constant, and the proofs of rule 13. |
| [`Chapter01/Section01_02_01_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_03/Lemmas.lean) | Section 1.2.1.3: adding real exponents. |
| [`Chapter01/Section01_02_01_03Version4_16/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_03Version4_16/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter01/Section01_02_01_05/Lemmas/QuadraticCubeRootArctanLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_01_05/Lemmas/QuadraticCubeRootArctanLog.lean) |  |
| [`Chapter01/Section01_02_02_01/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_02_01/RuleLemmas.lean) | Section 1.2.2.1, about the statements of its rules: where rule 24 is defined. |
| [`Chapter01/Section01_02_02_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_02_02/Lemmas.lean) | Section 1.2.2.2: the quartic `a + b x² + c x⁴`, and shifted exponents of `x`. |
| [`Chapter01/Section01_02_02_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_02_03/Lemmas.lean) | Section 1.2.2.3: the square of a root, and bounds for its power. |
| [`Chapter01/Section01_02_02_04/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_02_04/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter01/Section01_02_03_02/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_03_02/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter01/Section01_02_03_03/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_03_03/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter01/Section01_02_03_03/Lemmas/RealIntegerLiterals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_03_03/Lemmas/RealIntegerLiterals.lean) | Section 1.2.3.3: the integers that the real numbers -1, 2, and -2 stand for. |
| [`Chapter01/Section01_02_03_04/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_03_04/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter01/Section01_02_03_04/Lemmas/ProvenanceOfExpansions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_02_03_04/Lemmas/ProvenanceOfExpansions.lean) | Where the expansion rules 51 to 75 of this section come from. |
| [`Chapter01/Section01_04_01/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter01/Section01_04_01/RuleLemmas.lean) | Section 1.4.1, about the statements of its rules: where the result of rule 56 is defined. |
| [`Chapter02/Section02_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter02/Section02_03/Lemmas.lean) | Section 2.3: exponentials with a real or complex base: where the exponent varies, and the laws of their powers. |
| [`Chapter02/Section02_03/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter02/Section02_03/RuleLemmas.lean) | Section 2.3, about the statements of its rules: the corrected form of rule 83. |
| [`Chapter03/Section03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03/Lemmas.lean) | Section 3: antiderivatives of `ln` of a linear function. |
| [`Chapter03/Section03_01_04/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_01_04/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter03/Section03_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_02/Lemmas.lean) | Section 3.2: the record of the source of older rules. |
| [`Chapter03/Section03_02_03/Lemmas/LogarithmOfNestedPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_02_03/Lemmas/LogarithmOfNestedPowers.lean) | Section 3.2.3: the derivative of `log (e (f A ^ p C ^ q) ^ r)` with linear `A` and `C`. |
| [`Chapter03/Section03_02_03/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_02_03/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter03/Section03_02_03/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_02_03/RuleLemmas.lean) | Section 3.2.3, about the statements of its rules: the corrected form of rule 1 and its proportional factors. |
| [`Chapter03/Section03_04/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_04/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter03/Section03_05/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_05/Lemmas.lean) | Section 3.5: reading the exponent `n + 1`. |
| [`Chapter03/Section03_05/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter03/Section03_05/RuleLemmas.lean) | Section 3.5, about the statements of its rules: the corrected form of rule 41. |
| [`Chapter04/Section04/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04/Lemmas.lean) | Section 4: coefficients, signs, and quotients in trigonometric integrands. |
| [`Chapter04/Section04_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01/Lemmas.lean) | Section 4.1: poles, and tangent and cotangent in terms of sine and cosine. |
| [`Chapter04/Section04_01_01_01/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_01_01/RuleLemmas.lean) | Section 4.1.1.1, about the statements of its rules: where rule 5 is defined. |
| [`Chapter04/Section04_01_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_02/Lemmas.lean) | Section 4.1.2: the product `√(a + b sin) √(c + d sin)` where the radicands are proportional to conjugates. |
| [`Chapter04/Section04_01_02_02/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_02_02/Lemmas.lean) | Section 4.1.2.2: changing the signs in a rule with two residual integrals. |
| [`Chapter04/Section04_01_04_02/Lemmas/LeftFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_04_02/Lemmas/LeftFactors.lean) | Section 4.1.4.2: the left factor of a product, or the expression itself. |
| [`Chapter04/Section04_01_05/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_05/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter04/Section04_01_05/Lemmas/ThreeIntegralExpansion.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_05/Lemmas/ThreeIntegralExpansion.lean) | Section 4.1.5: an expansion into three integrals, and the identity `sin² + cos² = 1` divided by `a² + b²`. |
| [`Chapter04/Section04_01_06/Lemmas/CosineSineSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_06/Lemmas/CosineSineSum.lean) | Section 4.1.6: the slopes of `a + b cos θ + c sin θ` and of its logarithm, with `θ = d + e x`. |
| [`Chapter04/Section04_01_06/Lemmas/SamplePhasePi.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_06/Lemmas/SamplePhasePi.lean) | Section 4.1.6: a counterexample at the angle π, on the branch cut of the logarithm of cos + sin. |
| [`Chapter04/Section04_01_06/Lemmas/SamplePythagoreanTriple.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_06/Lemmas/SamplePythagoreanTriple.lean) | Section 4.1.6: a counterexample at the angle with cosine 3/5 and sine 4/5. |
| [`Chapter04/Section04_01_06/Lemmas/ThinLogarithmCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_06/Lemmas/ThinLogarithmCuts.lean) | Section 4.1.6: the branch cut of `ln(a + b cos θ + c sin θ)` is thin. |
| [`Chapter04/Section04_01_06/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_06/Lemmas.lean) | Section 4.1.6: sample values, and slopes that are not zero. |
| [`Chapter04/Section04_01_10/Lemmas/PowersPlusOneAndTwo.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_10/Lemmas/PowersPlusOneAndTwo.lean) | Section 4.1.10: `z ^ (k + 1)` and `z ^ (k + 2)` as multiples of `z ^ k`. |
| [`Chapter04/Section04_01_12/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_12/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter04/Section04_01_12/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_12/Lemmas.lean) | Section 4.1.12: the record of the source of older rules. |
| [`Chapter04/Section04_01_13/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_01_13/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter04/Section04_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_03/Lemmas.lean) | Section 4.3: integer exponents, and squares of tangent and cotangent. |
| [`Chapter04/Section04_03_02_01/Lemmas/IntegerProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_03_02_01/Lemmas/IntegerProducts.lean) | Section 4.3.2.1: the complex numbers `2 * 2` and `-(2 * 2)` are integers. |
| [`Chapter04/Section04_03_02_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_03_02_01/Lemmas.lean) | Section 4.3.2.1: more integer exponents. |
| [`Chapter04/Section04_03_09/Lemmas/DoubledExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_03_09/Lemmas/DoubledExponents.lean) | Section 4.3.9: `u ^ (2 p)` as the square of `u ^ p`. |
| [`Chapter04/Section04_05/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_05/Lemmas.lean) | Section 4.5: where `a + b csc(e + f x)` under a root is positive. |
| [`Chapter04/Section04_05_04_02/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_05_04_02/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter04/Section04_05_09/Lemmas/DoubledExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_05_09/Lemmas/DoubledExponents.lean) | Section 4.5.9: `u ^ (2 p)` as the square of `u ^ p`. |
| [`Chapter04/Section04_07_04/Lemmas/AffineDoubleAngle.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_04/Lemmas/AffineDoubleAngle.lean) |  |
| [`Chapter04/Section04_07_04/Lemmas/DoubleAngle.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_04/Lemmas/DoubleAngle.lean) | Section 4.7.4: products of powers of `cos u` or `sin u` and `sin 2u`, and `cos u + sin u + √sin 2u`. |
| [`Chapter04/Section04_07_04/Lemmas/DoubleAnglePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_04/Lemmas/DoubleAnglePowers.lean) | Section 4.7.4: powers and the logarithmic derivative at a double angle, `d / b = 2`. |
| [`Chapter04/Section04_07_04/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_04/Lemmas.lean) | Section 4.7.4: a linear argument that is twice another. |
| [`Chapter04/Section04_07_06/Lemmas/PartsForIntegerPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_06/Lemmas/PartsForIntegerPowers.lean) | Section 4.7.6: integration by parts for `L ^ m * S ^ n * g` with integer exponents. |
| [`Chapter04/Section04_07_08/Lemmas/LogarithmBranches.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_08/Lemmas/LogarithmBranches.lean) | Section 4.7.8: sin and cos of the logarithm of a monomial, and the condition that its branch doesn't matter. |
| [`Chapter04/Section04_07_09/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter04/Section04_07_09/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter05/Section05_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_01/Lemmas.lean) | Section 5.1: where arcsine is differentiable: the argument lies strictly between -1 and 1. |
| [`Chapter05/Section05_01_04/Lemmas/IntegerExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_01_04/Lemmas/IntegerExponents.lean) | Section 5.1.4: the integer that `(k + 1) - 1` stands for. |
| [`Chapter05/Section05_01_04/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_01_04/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter05/Section05_01_04/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_01_04/Lemmas.lean) | Section 5.1.4: a sample point. |
| [`Chapter05/Section05_01_04/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_01_04/RuleLemmas.lean) | Section 5.1.4, about the statements of its rules: where rules 9 and 10 apply. |
| [`Chapter05/Section05_01_05/Lemmas/LeftFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_01_05/Lemmas/LeftFactors.lean) | Section 5.1.5: the left factor of a product, or 1. |
| [`Chapter05/Section05_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_03/Lemmas.lean) | Section 5.3: the derivative of `arctan(1 / f)`. |
| [`Chapter05/Section05_03_04/Lemmas/Arctangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_03_04/Lemmas/Arctangent.lean) | Section 5.3.4: a short name for the inverse tangent of an expression. |
| [`Chapter05/Section05_03_07/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_03_07/RuleLemmas.lean) | Section 5.3.7, about the statements of its rules: the corrected forms of rules 50 and 52. |
| [`Chapter05/Section05_05/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter05/Section05_05/Lemmas.lean) | Section 5.5: where arcsine and arccosine are defined over ℝ. |
| [`Chapter06/Section06_01_11/Lemmas/ReversedBinomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter06/Section06_01_11/Lemmas/ReversedBinomials.lean) | Section 6.1.11: `a + b w ^ n` as `w ^ n` times the binomial `b + a w ^ (-n)`. |
| [`Chapter06/Section06_01_12/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter06/Section06_01_12/Lemmas.lean) | Rubi section 6.1.12: lemmas (core v2 layout, docs/core-v2.md). |
| [`Chapter06/Section06_07_06/Lemmas/DerivativeValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter06/Section06_07_06/Lemmas/DerivativeValues.lean) | Section 6.7.6: the value of a derivative, read from the proof that it is one. |
| [`Chapter06/Section06_07_08/Lemmas/LogarithmBranches.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter06/Section06_07_08/Lemmas/LogarithmBranches.lean) | Section 6.7.8: sinh and cosh of a logarithm on another branch, and the condition that the branch doesn't matter. |
| [`Chapter07/Section07/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07/Lemmas.lean) | Section 7: linear arguments, and canceling a factor. |
| [`Chapter07/Section07_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_01/Lemmas.lean) | Section 7.1: taking `d` out of `√(d + e x²)`. |
| [`Chapter07/Section07_01_04/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_01_04/RuleLemmas.lean) | Section 7.1.4, about the statements of its rules: where rule 5 applies. |
| [`Chapter07/Section07_02_04/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_02_04/RuleLemmas.lean) | Section 7.2.4, about the statements of its rules: where rule 8 applies, and sample points for the corrected rules 3, 4, 6, and 19. |
| [`Chapter07/Section07_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03/Lemmas.lean) | Section 7.3: derivatives of `artanh`, `artanh` as a logarithm, and `exp(n artanh(a x))`. |
| [`Chapter07/Section07_03_01/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_01/Lemmas.lean) | Section 7.3.1: `artanh` as logarithms, and powers of `1 / x`. |
| [`Chapter07/Section07_03_02/Lemmas/ScaledPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_02/Lemmas/ScaledPowers.lean) | Section 7.3.2: a product of an integer, a power of `d t`, and a power of `t`. |
| [`Chapter07/Section07_03_04/Lemmas/HyperbolicArctangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_04/Lemmas/HyperbolicArctangent.lean) | Section 7.3.4: a short name for the inverse hyperbolic tangent of an expression. |
| [`Chapter07/Section07_03_04/Lemmas/InverseBounds.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_04/Lemmas/InverseBounds.lean) | A number whose inverse lies strictly between -1 and 1 is neither 1 nor -1. |
| [`Chapter07/Section07_03_04/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_04/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter07/Section07_03_06/Lemmas/Exponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_06/Lemmas/Exponential.lean) | Section 7.3.6: a short name for the exponential of an expression. |
| [`Chapter07/Section07_03_06/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_06/Lemmas.lean) | Section 7.3.6: `exp(n artanh(a x))` as a quotient of powers. |
| [`Chapter07/Section07_03_06/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_06/RuleLemmas.lean) | Section 7.3.6, about the statements of its rules: rule 47 and its remaining integral are defined at different points. |
| [`Chapter07/Section07_03_07/Lemmas/ArtanhOverSqrtQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_07/Lemmas/ArtanhOverSqrtQuadratic.lean) | Section 7.3.7: the derivative of `artanh (c x / sqrt (a + c ^ 2 x ^ 2))`. |
| [`Chapter07/Section07_03_07/Lemmas/Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_07/Lemmas/Provenance.lean) | Where the rules of this section come from. |
| [`Chapter07/Section07_03_07/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter07/Section07_03_07/RuleLemmas.lean) | Section 7.3.7, about the statements of its rules: the derivative that rule 20 needs, and the corrected forms of rules 48 and 50. |
| [`Chapter08/Section08_03/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_03/Lemmas.lean) | Section 8.3: the exponential integrals `Ei` and `E_n`: `ExponentialIntegralEDerivativeLaws`, for both domains. |
| [`Chapter08/Section08_03/LemmasExpIntegralERecurrence.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_03/LemmasExpIntegralERecurrence.lean) | Section 8.3: the recurrence of `E_n`: `ExponentialIntegralERecurrenceLaws`. |
| [`Chapter08/Section08_04/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_04/Lemmas.lean) | Section 8.4: the sine and cosine integrals, for both domains. |
| [`Chapter08/Section08_05/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_05/Lemmas.lean) | Section 8.5: the hyperbolic sine and cosine integrals, for both domains. |
| [`Chapter08/Section08_06/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_06/Lemmas.lean) | Section 8.6: the incomplete gamma function: `IncompleteGammaDerivativeLaws`, for both domains. |
| [`Chapter08/Section08_06/LemmasGammaAndIncompleteGammaPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_06/LemmasGammaAndIncompleteGammaPowers.lean) | Section 8.6: the powers in the derivative of `Γ(s, x)`: `IncompleteGammaPowerLaws`; the functions `Γ` and `ψ`: `GammaDerivativeLaws`. |
| [`Chapter08/Section08_08/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_08/Lemmas.lean) | Section 8.8: `ln(1 - z)` in rules with polylogarithms. |
| [`Chapter08/Section08_09/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_09/Lemmas.lean) | Section 8.9: the product logarithm: `ProductLogarithmDerivativeLaws`, for both domains, and derivatives of its powers. |
| [`Chapter08/Section08_09/LemmasProductLogPositivityAndOpenMap.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/Chapter08/Section08_09/LemmasProductLogPositivityAndOpenMap.lean) | Section 8.9: where the product logarithm is positive, and that it maps neighborhoods onto neighborhoods. |

## Checks at sample points

| File | About |
|---|---|
| [`Witnesses/Algebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/Algebraic.lean) | Checks of rules (algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/Applies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/Applies.lean) | What it means that a rule applies at a sample point: its conditions hold, and its integrand is defined near the point (in some forms, also nonzero). |
| [`Witnesses/Exponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/Exponential.lean) | Checks of rules (exponential): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/General.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/General.lean) | Checks of rules (general): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/HyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/HyperbolicSine.lean) | Checks of rules (hyperbolic sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseHyperbolic.lean) | Checks of rules (inverse hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolicCosine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseHyperbolicCosine.lean) | Checks of rules (inverse hyperbolic cosine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseHyperbolicSine.lean) | Checks of rules (inverse hyperbolic sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolicTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseHyperbolicTangent.lean) | Checks of rules (inverse hyperbolic tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseSine.lean) | Checks of rules (inverse sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseTangent.lean) | Checks of rules (inverse tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseTangentSamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseTangentSamples.lean) | Points where the rules with inverse tangent, cotangent, and their hyperbolic forms apply. |
| [`Witnesses/InverseTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/InverseTrigonometric.lean) | Checks of rules (inverse trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/LogarithmProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/LogarithmProducts.lean) | Checks of rules (logarithm products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/MiscellaneousAlgebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/MiscellaneousAlgebraic.lean) | Checks of rules (miscellaneous algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/MiscellaneousHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/MiscellaneousHyperbolic.lean) | Checks of rules (miscellaneous hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/MiscellaneousTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/MiscellaneousTrigonometric.lean) | Checks of rules (miscellaneous trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/SampleValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/SampleValues.lean) | Sample values of the coefficients, and bounds at the sample points, that several files of checks use. |
| [`Witnesses/Secant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/Secant.lean) | Checks of rules (secant): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/Tangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/Tangent.lean) | Checks of rules (tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/TangentSamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/TangentSamples.lean) | Points where rules 19 and 20 of section 4.3.9 apply. |
| [`Witnesses/Trigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSRTest/Witnesses/Trigonometric.lean) | Checks of rules (trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
