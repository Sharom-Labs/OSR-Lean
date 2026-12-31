(* Extends the released Rubi file 1.2.2.3.m.
   These rules are not part of released Rubi. *)

(* Fall back to the two-binomial family when the quadratic is a factor of
   the quartic. Use the real or the principal-complex definition as appropriate. *)

(* Literal biquadratic with no quadratic term: keep the two ordinary powers. *)
(* integration.rubiExtension01_02_02_03SharedFactorPositiveEvenReal *)
Int[(d_.+e_.*x_^2)*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{v = -(c*d)+c*e*x^2},
    Dist[((d+e*x^2)*(a+c*x^4)^p)*((d+e*x^2)^(p+1)*v^p)^(-1),
      Int[(d+e*x^2)^(p+1)*v^p, x], x]] /;
  FreeQ[{a,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2+c*d*d, 0] && GeQ[-(c*d), 0] && GeQ[c*e, 0]

(* Nonnegative complementary binomial: pass two ordinary powers to the receiver. *)
(* integration.rubiExtension01_02_02_03SharedFactorPositiveReal *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{v = b*e-c*d+c*e*x^2},
    Dist[((d+e*x^2)*(a+b*x^2+c*x^4)^p)*((d+e*x^2)^(p+1)*v^p)^(-1),
      Int[(d+e*x^2)^(p+1)*v^p, x], x]] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2-b*d*e+c*d*d, 0] && GeQ[b*e-c*d, 0] && GeQ[c*e, 0]

(* Invert the exterior chart when the shared factor stays positive. *)
(* Literal exterior charts. The positive quartic forces |e*x^2|>|d|. *)
(* integration.rubiExtension01_02_02_03SharedFactorLiteralPositiveExterior *)
Int[(d_.+e_.*x_^2)*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  Dist[-((1/e^2)^p),
    Subst[Int[x^(-4*p+(-4))*((e+d*x^2)^(p+1)*(c*e+(-(c*d))*x^2)^p),x],x,1/x],x] /;
  FreeQ[{a,c,d,e,p}, x] && GtQ[c,0] && GtQ[e,0] && EqQ[a*e^2+c*d*d,0] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_03SharedFactorLiteralExterior *)
Int[(d_.+e_.*x_^2)*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  Dist[(1/e^2)^p,
    Subst[Int[x^(-4*p+(-4))*(((-e+(-d)*x^2)^(p+1))*(-(c*e)+(-(-(c*d)))*x^2)^p),x],x,1/x],x] /;
  FreeQ[{a,c,d,e,p}, x] && GtQ[c,0] && GtQ[0,e] && EqQ[a*e^2+c*d*d,0] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_03SharedFactorPositiveExterior *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  Dist[-((1/e^2)^p),
    Subst[Int[x^(-4*p+(-4))*((e+d*x^2)^(p+1)*(c*e+(b*e-c*d)*x^2)^p),x],x,1/x],x] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e,0] && EqQ[a*e^2-b*d*e+c*d*d,0] && GeQ[d,0] &&
    GeQ[e,0] && GeQ[0,b*e-c*d] && IntegerQ[p+1/2]

(* The shared factor can instead certify positivity on its own. *)
(* integration.rubiExtension01_02_02_03SharedFactorPositiveShared *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{v = b*e-c*d+c*e*x^2},
    Dist[((d+e*x^2)*(a+b*x^2+c*x^4)^p)*((d+e*x^2)^(p+1)*v^p)^(-1),
      Int[(d+e*x^2)^(p+1)*v^p, x], x]] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2-b*d*e+c*d*d, 0] && GeQ[d, 0] && GeQ[e, 0]

(* Reciprocal chart for the exterior half orders, before the plain sign reversal. *)
(* integration.rubiExtension01_02_02_03SharedFactorExterior *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  Dist[(1/e^2)^p,
    Subst[Int[x^(-4*p+(-4))*(((-e+(-d)*x^2)^(p+1))*(-(c*e)+(-(b*e-c*d))*x^2)^p),x],x,1/x],x] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e,0] && EqQ[a*e^2-b*d*e+c*d*d,0] && GeQ[d,0] &&
    GeQ[0,b*e-c*d] && GeQ[0,c*e] && IntegerQ[p+1/2]

(* Reverse both affine factors when the complementary factor is nonpositive. *)
(* integration.rubiExtension01_02_02_03SharedFactorNegativeComplement *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = -d+(-e)*x^2},
    With[{v = -(b*e-c*d)+(-(c*e))*x^2},
      Dist[((d+e*x^2)*(a+b*x^2+c*x^4)^p)*(u^(p+1)*v^p)^(-1),
        Int[u^(p+1)*v^p, x], x]]] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2-b*d*e+c*d*d, 0] && GeQ[0,b*e-c*d] && GeQ[0,c*e]

(* integration.rubiExtension01_02_02_03SharedFactorReal *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{v = b*e-c*d+c*e*x^2},
    Dist[((d+e*x^2)*(a+b*x^2+c*x^4)^p)*(Abs[d+e*x^2]^(p+1)*Abs[v]^p)^(-1),
      Int[Abs[d+e*x^2]^(p+1)*Abs[v]^p, x], x]] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2-b*d*e+c*d*d, 0]

(* integration.rubiExtension01_02_02_03SharedFactorComplex *)
Int[(d_.+e_.*x_^2)*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{v = b*e-c*d+c*e*x^2},
    Dist[((d+e*x^2)*(a+b*x^2+c*x^4)^p)*((d+e*x^2)^(p+1)*v^p)^(-1),
      Int[(d+e*x^2)^(p+1)*v^p, x], x]] /;
  FreeQ[{a,b,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2-b*d*e+c*d*d, 0] && NeQ[c, 0]

(* integration.rubiExtension01_02_02_03SharedBiquadraticFactorComplex *)
Int[(d_.+e_.*x_^2)*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{v = -(c*d)+c*e*x^2},
    Dist[((d+e*x^2)*(a+c*x^4)^p)*((d+e*x^2)^(p+1)*v^p)^(-1),
      Int[(d+e*x^2)^(p+1)*v^p, x], x]] /;
  FreeQ[{a,c,d,e,p}, x] && NeQ[e, 0] && EqQ[a*e^2+c*d*d, 0]

(* An integral quartic order needs neither absolute factors nor a phase ratio.
   These rules come before the conic charts, which turn a power of -2 or lower
   into a rational function with an unfactored quartic. The two integer poles
   are separated in 1.1.2.5. *)
(* integration.rubiExtension01_02_02_03FactorIntegerGeneral *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && NeQ[c, 0] && GeQ[b^2-4*a*c, 0] && IntegerQ[p]

(* integration.rubiExtension01_02_02_03FactorIntegerReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,p,q}, x] && NeQ[c, 0] && GeQ[-(4*a*c), 0] && IntegerQ[p]

(* The same over the complex numbers for every discriminant, for symbols too. *)
(* integration.rubiExtension01_02_02_03FactorIntegerComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && NeQ[c, 0] && IntegerQ[p]

(* integration.rubiExtension01_02_02_03FactorIntegerLiteralComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,p,q}, x] && NeQ[c, 0] && IntegerQ[p]

(* Real conic charts. Use the finite chart when d is positive; otherwise
   the infinity chart covers the real locus with a nonzero radicand. *)

(* integration.rubiExtension01_02_02_03ConicLiteralFiniteReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = ((2*Sqrt[d])*x)/(e-x^2)},
    Subst[Int[(2*((d+e*u^2)^(q+1/2)*(a+c*u^4)^p))/(e-x^2),x],
      x,(e*x)/(Sqrt[d+e*x^2]+Sqrt[d])]] /;
  FreeQ[{a,c,d,e,p,q}, x] && IntegerQ[p] && IntegerQ[q+1/2] && GtQ[d,0] && NeQ[e,0]

(* integration.rubiExtension01_02_02_03ConicLiteralInfinityReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((d+e*u^2)^(q+1/2)*(a+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,c,d,e,p,q}, x] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && GtQ[e,0]

(* Principal complex conic chart; the coefficient Sqrt[e] is constant. *)

(* integration.rubiExtension01_02_02_03ConicLiteralInfinityComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((d+e*u^2)^(q+1/2)*(a+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,c,d,e,p,q}, x] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && NeQ[e,0]

(* integration.rubiExtension01_02_02_03ConicFiniteReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = ((2*Sqrt[d])*x)/(e-x^2)},
    Subst[Int[(2*((d+e*u^2)^(q+1/2)*(a+b*u^2+c*u^4)^p))/(e-x^2),x],
      x,(e*x)/(Sqrt[d+e*x^2]+Sqrt[d])]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && IntegerQ[p] && IntegerQ[q+1/2] && GtQ[d,0] && NeQ[e,0]

(* integration.rubiExtension01_02_02_03ConicInfinityReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((d+e*u^2)^(q+1/2)*(a+b*u^2+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && GtQ[e,0]

(* Principal complex conic chart; the coefficient Sqrt[e] is constant. *)

(* integration.rubiExtension01_02_02_03ConicInfinityComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((d+e*u^2)^(q+1/2)*(a+b*u^2+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && NeQ[e,0]

(* A zero intercept leaves a quadratic in the square variable. The
   multiplier preserves the real sign or the principal complex sheet. *)

(* integration.rubiExtension01_02_02_03ZeroInterceptLiteralReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Abs[x],
    Subst[Int[(e^(q+1/2)/(2*Sqrt[e]))*(x^(q+1/2-1)*(a+c*x^2)^p),x],x,x^2],x] /;
  FreeQ[{a,c,d,e,p,q},x] && EqQ[d,0] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_03ZeroInterceptReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Abs[x],
    Subst[Int[(e^(q+1/2)/(2*Sqrt[e]))*(x^(q+1/2-1)*(a+b*x+c*x^2)^p),x],x,x^2],x] /;
  FreeQ[{a,b,c,d,e,p,q},x] && EqQ[d,0] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_03ZeroInterceptLiteralComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Sqrt[d+e*x^2],
    Subst[Int[(e^(q+1/2)/2)*(x^(q+1/2-1)*(a+c*x^2)^p),x],x,x^2],x] /;
  FreeQ[{a,c,d,e,p,q},x] && EqQ[d,0] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_03ZeroInterceptComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Sqrt[d+e*x^2],
    Subst[Int[(e^(q+1/2)/2)*(x^(q+1/2-1)*(a+b*x+c*x^2)^p),x],x,x^2],x] /;
  FreeQ[{a,b,c,d,e,p,q},x] && EqQ[d,0] && IntegerQ[q+1/2]

(* Unweighted fallback. The shared-factor definitions above have priority. *)

(* integration.rubiExtension01_02_02_03FactorPositiveReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && GtQ[c,0] && GeQ[b+Sqrt[b^2-4*a*c],0]

(* integration.rubiExtension01_02_02_03FactorNegativeReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(-4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+b+s)^p*((-2*c*x^2)-b+s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && GtQ[0,c] && GeQ[b^2-4*a*c,0]

(* integration.rubiExtension01_02_02_03FactorNegativeEvenReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(-4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+s)^p*((-2*c*x^2)+s)^p), x], x]] /;
  FreeQ[{a,c,d,e,p,q},x] && GtQ[0,c] && GeQ[-(4*a*c),0]

(* integration.rubiExtension01_02_02_03FactorPositiveEvenReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(4*c)^(-p), Int[(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,p,q},x] && GtQ[c,0] && GeQ[-(4*a*c),0]

(* integration.rubiExtension01_02_02_03FactorReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(a+b*x^2+c*x^4)^p*(Abs[2*c*x^2+b+s]^p*Abs[2*c*x^2+b-s]^p)^(-1),
      Int[(d+e*x^2)^q*(Abs[2*c*x^2+b+s]^p*Abs[2*c*x^2+b-s]^p), x], x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && NeQ[c,0] && GeQ[b^2-4*a*c,0]

(* integration.rubiExtension01_02_02_03FactorComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(a+b*x^2+c*x^4)^p*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p)^(-1),
      Int[(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,p,q}, x] && NeQ[c,0]

(* integration.rubiExtension01_02_02_03BiquadraticFactorComplex *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(a+c*x^4)^p*((2*c*x^2+s)^p*(2*c*x^2-s)^p)^(-1),
      Int[(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,p,q}, x] && NeQ[c,0]

(* A radical quotient with only a simple pole in the cubic coordinate.
   The signed chart is regular at x = 0 when d is positive. *)

(* integration.rubiExtension01_02_02_03SignedLiteralSimplePoleReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{t = (-d)/e},
    With[{a0 = a+c*t^2},
      With[{lead = (-d)*a0},
        With[{r = e/d},
          With[{al = (-(2*c*t))/(2*a0)},
            With[{be = Sqrt[4*a*c]/(2*a0)},
              With[{len = Sqrt[(r-al)^2+be^2]},
                With[{dir = lead/Abs[lead]},
                  With[{h = dir*len},
                    With[{g = Sqrt[Abs[lead]*(len^2*len)]},
                      With[{k = (1-(dir*(r-al))/len)/2},
                        With[{s = (-r)/h},
                          Dist[(-e)/(2*g),
                            Subst[Int[2/((x^2-s)*Sqrt[(1+x^2)^2-4*k*x^2]),x],
                              x,(Sqrt[e^2/(Abs[d]*len)]*x)/Sqrt[d+e*x^2]],x]]]]]]]]]]]]] /;
  FreeQ[{a,c,d,e,p,q},x] && GtQ[4*a*c,0] && NeQ[d,0] && NeQ[e,0] && EqQ[q,1/2] && EqQ[p,-(1/2)]

(* integration.rubiExtension01_02_02_03SignedSimplePoleReal *)
Int[(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{t = (-d)/e},
    With[{a0 = a+b*t+c*t^2},
      With[{lead = (-d)*a0},
        With[{r = e/d},
          With[{al = (-(b+2*c*t))/(2*a0)},
            With[{be = Sqrt[4*a*c-b^2]/(2*a0)},
              With[{len = Sqrt[(r-al)^2+be^2]},
                With[{dir = lead/Abs[lead]},
                  With[{h = dir*len},
                    With[{g = Sqrt[Abs[lead]*(len^2*len)]},
                      With[{k = (1-(dir*(r-al))/len)/2},
                        With[{s = (-r)/h},
                          Dist[(-e)/(2*g),
                            Subst[Int[2/((x^2-s)*Sqrt[(1+x^2)^2-4*k*x^2]),x],
                              x,(Sqrt[e^2/(Abs[d]*len)]*x)/Sqrt[d+e*x^2]],x]]]]]]]]]]]]] /;
  FreeQ[{a,b,c,d,e,p,q},x] && GtQ[4*a*c-b^2,0] && NeQ[d,0] && NeQ[e,0] && EqQ[q,1/2] && EqQ[p,-(1/2)]
