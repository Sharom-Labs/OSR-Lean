(* Extends the released Rubi file 1.2.2.4.m.
   These rules are not part of released Rubi. *)

(* Fallbacks for weighted even quartics. Keep the released rules ahead of these.
   The real fallbacks precede the principal-complex fallback, which uses
   the joint chart off the cuts of the two new bases. *)

(* Integral quartic order needs neither absolute factors nor a phase ratio. *)
(* integration.rubiExtension01_02_02_04FactorIntegerReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(4*c)^(-p), Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && NeQ[c, 0] && GeQ[b^2-4*a*c, 0] && IntegerQ[p]

(* integration.rubiExtension01_02_02_04FactorIntegerEven *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(4*c)^(-p), Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && NeQ[c,0] && GeQ[-(4*a*c),0] && IntegerQ[p]

(* A nonnegative upper intercept allows a direct split with positive scale. *)
(* integration.rubiExtension01_02_02_04FactorPositiveReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(4*c)^(-p), Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && GtQ[c,0] && GeQ[b+Sqrt[b^2-4*a*c],0]

(* Reverse the lower factor when the leading coefficient is negative. *)
(* integration.rubiExtension01_02_02_04FactorNegativeReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(-4*c)^(-p), Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+b+s)^p*((-2*c*x^2)-b+s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && GtQ[0,c] && GeQ[b^2-4*a*c,0]

(* integration.rubiExtension01_02_02_04FactorNegativeEvenReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(-4*c)^(-p), Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+s)^p*((-2*c*x^2)+s)^p), x], x]] /;
  FreeQ[{a,c,d,e,f,m,p,q},x] && GtQ[0,c] && GeQ[-(4*a*c),0]

(* integration.rubiExtension01_02_02_04FactorPositiveEvenReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(4*c)^(-p), Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,f,m,p,q},x] && GtQ[c,0] && GeQ[-(4*a*c),0]

(* integration.rubiExtension01_02_02_04FactorReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(a+b*x^2+c*x^4)^p*(Abs[2*c*x^2+b+s]^p*Abs[2*c*x^2+b-s]^p)^(-1),
      Int[(f*x)^m*(d+e*x^2)^q*(Abs[2*c*x^2+b+s]^p*Abs[2*c*x^2+b-s]^p), x], x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && NeQ[c, 0] && GeQ[b^2-4*a*c, 0]

(* integration.rubiExtension01_02_02_04FactorComplex *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[b^2-4*a*c]},
    Dist[(a+b*x^2+c*x^4)^p*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p)^(-1),
      Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+b+s)^p*(2*c*x^2+b-s)^p), x], x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && NeQ[c, 0]

(* integration.rubiExtension01_02_02_04BiquadraticFactorComplex *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{s = Sqrt[-(4*a*c)]},
    Dist[(a+c*x^4)^p*((2*c*x^2+s)^p*(2*c*x^2-s)^p)^(-1),
      Int[(f*x)^m*(d+e*x^2)^q*((2*c*x^2+s)^p*(2*c*x^2-s)^p), x], x]] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && NeQ[c, 0]

(* Real terminals in the signed coordinate of the cubic with a conjugate pair.
   Keep them ahead of expansion of these normalized kernels. *)

(* integration.rubiExtension01_02_02_04CubicFirst *)
Int[2/Sqrt[(1+x_^2)^2-4*k_.*x_^2], x_Symbol] :=
  EllipticF[2*ArcTan[x],k] /;
  FreeQ[k,x] && LtQ[k,1]

(* integration.rubiExtension01_02_02_04CubicSecond *)
Int[(2*x_^2)/Sqrt[(1+x_^2)^2-4*k_.*x_^2], x_Symbol] :=
  With[{th = 2*ArcTan[x]},
    ((2*Sin[th])*Sqrt[1-k*Sin[th]^2])/(1+Cos[th])+EllipticF[th,k]-2*EllipticE[th,k]] /;
  FreeQ[k,x] && LtQ[k,1]

(* integration.rubiExtension01_02_02_04CubicPoleMinusOne *)
Int[2/((x_^2-s_)*Sqrt[(1+x_^2)^2-4*k_.*x_^2]), x_Symbol] :=
  With[{th = 2*ArcTan[x]},
    With[{u = Sin[th]/Sqrt[1-k*Sin[th]^2]},
      (EllipticF[th,k]+ArcTan[Sqrt[k]*u]/Sqrt[k])/2]] /;
  FreeQ[{k,s},x] && LtQ[k,1] && EqQ[s,-1] && GtQ[k,0]

(* integration.rubiExtension01_02_02_04CubicPolePlusOne *)
Int[2/((x_^2-s_)*Sqrt[(1+x_^2)^2-4*k_.*x_^2]), x_Symbol] :=
  With[{th = 2*ArcTan[x]},
    With[{u = Sin[th]/Sqrt[1-k*Sin[th]^2]},
      With[{b = Sqrt[-(k-1)]},
        -(EllipticF[th,k]+Log[Abs[(1+b*u)/(1-b*u)]]/(2*b))/2]]] /;
  FreeQ[{k,s},x] && LtQ[k,1] && EqQ[s,1]

(* integration.rubiExtension01_02_02_04CubicPoleNegative *)
Int[2/((x_^2-s_)*Sqrt[(1+x_^2)^2-4*k_.*x_^2]), x_Symbol] :=
  With[{th = 2*ArcTan[x]},
    With[{u = Sin[th]/Sqrt[1-k*Sin[th]^2]},
      With[{n = (1+s)^2/(4*s)},
        -EllipticF[th,k]/(1+s)+
          (2*((1-s)*EllipticPi[n,th,k]+(1+s)*(ArcTan[Sqrt[k-n]*u]/Sqrt[k-n])))/((1+s)*(-4*s))]]] /;
  FreeQ[{k,s},x] && LtQ[k,1] && LtQ[s,0] && NeQ[s,-1] && GtQ[k,(1+s)^2/(4*s)]

(* integration.rubiExtension01_02_02_04CubicPolePositive *)
Int[2/((x_^2-s_)*Sqrt[(1+x_^2)^2-4*k_.*x_^2]), x_Symbol] :=
  With[{th = 2*ArcTan[x]},
    With[{n = (1+s)^2/(4*s)},
      With[{v = Sqrt[n-k]*(Sin[th]/Sqrt[1-k*Sin[th]^2])},
        With[{l = (1-s)/(1+s)},
          With[{h = 1-(k/n)*Sin[th]^2},
            With[{j = Log[(h*(1+v)^2+(Cos[th]+l*v)^2)/((Cos[th]-l*v)^2+h*(1-v)^2)]/(2*Sqrt[n-k])},
              -EllipticF[th,k]/(1+s)+
                (2*((1-s)*(EllipticF[th,k]-EllipticPi[k/n,th,k])+(1+s)*j))/((1+s)*(-4*s))]]]]]] /;
  FreeQ[{k,s},x] && LtQ[k,1] && GtQ[s,0] && NeQ[s,1]

(* Real conic charts. Use the finite chart when d is positive; otherwise
   the infinity chart covers the real locus with a nonzero radicand. *)

(* Literal biquadratic conic charts. *)
(* integration.rubiExtension01_02_02_04ConicLiteralFiniteReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = ((2*Sqrt[d])*x)/(e-x^2)},
    Subst[Int[(2*((f*u)^m*(d+e*u^2)^(q+1/2)*(a+c*u^4)^p))/(e-x^2),x],
      x,(e*x)/(Sqrt[d+e*x^2]+Sqrt[d])]] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && IntegerQ[m] && IntegerQ[p] && IntegerQ[q+1/2] && GtQ[d,0] && NeQ[e,0]

(* integration.rubiExtension01_02_02_04ConicLiteralInfinityReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((f*u)^m*(d+e*u^2)^(q+1/2)*(a+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && IntegerQ[m] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && GtQ[e,0]

(* integration.rubiExtension01_02_02_04ConicLiteralInfinityComplex *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((f*u)^m*(d+e*u^2)^(q+1/2)*(a+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && IntegerQ[m] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && NeQ[e,0]

(* integration.rubiExtension01_02_02_04ConicFiniteReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = ((2*Sqrt[d])*x)/(e-x^2)},
    Subst[Int[(2*((f*u)^m*(d+e*u^2)^(q+1/2)*(a+b*u^2+c*u^4)^p))/(e-x^2),x],
      x,(e*x)/(Sqrt[d+e*x^2]+Sqrt[d])]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && IntegerQ[m] && IntegerQ[p] && IntegerQ[q+1/2] && GtQ[d,0] && NeQ[e,0]

(* integration.rubiExtension01_02_02_04ConicInfinityReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((f*u)^m*(d+e*u^2)^(q+1/2)*(a+b*u^2+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && IntegerQ[m] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && GtQ[e,0]

(* Principal complex conic chart; the coefficient Sqrt[e] is constant. *)

(* integration.rubiExtension01_02_02_04ConicInfinityComplex *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = (x-d/x)/(2*Sqrt[e])},
    Subst[Int[((f*u)^m*(d+e*u^2)^(q+1/2)*(a+b*u^2+c*u^4)^p)/(Sqrt[e]*x),x],
      x,Sqrt[d+e*x^2]+Sqrt[e]*x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && IntegerQ[m] && IntegerQ[p] && IntegerQ[q+1/2] && NeQ[d,0] && NeQ[e,0]

(* The shared reducer receives the cubic before the elliptic change of
   variable. The local sign converts its positive root to the source sheet. *)

(* integration.rubiExtension01_02_02_04ReciprocalLiteralCubicReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{tau = -d/e},
    With[{at = a+c*tau^2},
      With[{lead = -d*at},
        With[{r = e/d},
          With[{al = -(2*c*tau)/(2*at)},
            With[{be = Sqrt[4*a*c]/(2*at)},
              With[{branch = (x-al)^2+be^2},
                With[{num = ((-((f^2*tau)^(m/2))*e^(q+1/2)*at^(p+1/2))/2)*
                    (x-r)^(m/2)*branch^(p+1/2)*x^(-(m/2+(q+1/2)+2*(p+1/2)))},
                  Dist[x/Abs[x], Subst[Int[num/Sqrt[lead*(x-r)*branch],x],x,e/(d+e*x^2)],x]]]]]]]]] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && GtQ[4*a*c,0] && NeQ[d,0] && NeQ[e,0] &&
  IntegerQ[m/2] && IntegerQ[q+1/2] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_04ReciprocalCubicReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{tau = -d/e},
    With[{at = a+b*tau+c*tau^2},
      With[{lead = -d*at},
        With[{r = e/d},
          With[{al = -(b+2*c*tau)/(2*at)},
            With[{be = Sqrt[4*a*c-b^2]/(2*at)},
              With[{branch = (x-al)^2+be^2},
                With[{num = ((-((f^2*tau)^(m/2))*e^(q+1/2)*at^(p+1/2))/2)*
                    (x-r)^(m/2)*branch^(p+1/2)*x^(-(m/2+(q+1/2)+2*(p+1/2)))},
                  Dist[x/Abs[x], Subst[Int[num/Sqrt[lead*(x-r)*branch],x],x,e/(d+e*x^2)],x]]]]]]]]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && GtQ[4*a*c-b^2,0] && NeQ[d,0] && NeQ[e,0] &&
  IntegerQ[m/2] && IntegerQ[q+1/2] && IntegerQ[p+1/2]

(* Zero intercept: the local multiplier retains the sign of the monomial
   sheet. The residual has at most one quadratic radical. *)

(* integration.rubiExtension01_02_02_04ZeroInterceptLiteralReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Abs[x],
    Subst[Int[((f^2)^(m/2)*e^(q+1/2)/(2*Sqrt[e]))*(x^(m/2+(q+1/2)-1)*(a+c*x^2)^p),x], x,x^2], x] /;
  FreeQ[{a,c,d,e,f,m,p,q}, x] && EqQ[d,0] && IntegerQ[m/2] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_04ZeroInterceptReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Abs[x],
    Subst[Int[((f^2)^(m/2)*e^(q+1/2)/(2*Sqrt[e]))*(x^(m/2+(q+1/2)-1)*(a+b*x+c*x^2)^p),x], x,x^2], x] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && EqQ[d,0] && IntegerQ[m/2] && IntegerQ[q+1/2]

(* Principal complex monomial sheet. The only moving radical in the
   multiplier is that of the source binomial. *)

(* integration.rubiExtension01_02_02_04ZeroInterceptLiteralComplex *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Sqrt[d+e*x^2],
    Subst[Int[((f^2)^(m/2)*e^(q+1/2)/2)*(x^(m/2+(q+1/2)-1)*(a+c*x^2)^p),x],x,x^2],x] /;
  FreeQ[{a,c,d,e,f,m,p,q},x] && EqQ[d,0] && IntegerQ[m/2] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_04ZeroInterceptComplex *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  Dist[x/Sqrt[d+e*x^2],
    Subst[Int[((f^2)^(m/2)*e^(q+1/2)/2)*(x^(m/2+(q+1/2)-1)*(a+b*x+c*x^2)^p),x],x,x^2],x] /;
  FreeQ[{a,b,c,d,e,f,m,p,q},x] && EqQ[d,0] && IntegerQ[m/2] && IntegerQ[q+1/2]

(* Constant binomial: retain its original power, and expose the cubic
   with all finite poles at branch factors. *)

(* integration.rubiExtension01_02_02_04ConstantBinomialLiteralReal *)
Int[(f_.*x_)^m_.*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{al = 0},
    With[{be = Sqrt[4*a*c]/(2*c)},
      Dist[x/Abs[x],
        Subst[Int[((f^2)^(m/2)*x^(m/2)*(a+c*x^2)^(p+1/2))/
          (2*Sqrt[(c*x)*((x-al)^2+be^2)]),x],x,x^2],x]]] /;
  FreeQ[{a,c,f,m,p}, x] && GtQ[4*a*c,0] &&
  IntegerQ[m/2] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_04ConstantBinomialReal *)
Int[(f_.*x_)^m_.*(d_.+e_.*x_^2)^q_.*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{al = -b/(2*c)},
    With[{be = Sqrt[4*a*c-b^2]/(2*c)},
      Dist[x/Abs[x],
        Subst[Int[((f^2)^(m/2)*x^(m/2)*d^q*(a+b*x+c*x^2)^(p+1/2))/
          (2*Sqrt[(c*x)*((x-al)^2+be^2)]),x],x,x^2],x]]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q}, x] && EqQ[e,0] && GtQ[4*a*c-b^2,0] &&
  IntegerQ[m/2] && IntegerQ[p+1/2]

(* Reduced cubic moments: center the linear term at the real branch root. *)

(* integration.rubiExtension01_02_02_04CubicChartFirst *)
Int[1/Sqrt[(lead_*(x_-r_))*((x_-al_)^2+be_^2)], x_Symbol] :=
  With[{len = Sqrt[(r-al)^2+be^2]},
    With[{dir = lead/Abs[lead]},
      With[{q = dir*len},
        With[{g = Sqrt[Abs[lead]*(len^2*len)]},
          With[{k = (1-(dir*(r-al))/len)/2},
            Dist[q/g,Subst[Int[2/Sqrt[(1+x^2)^2-4*k*x^2],x],x,Sqrt[(x-r)/q]],x]]]]]] /;
  FreeQ[{lead,r,al,be},x] && NeQ[be,0]

(* integration.rubiExtension01_02_02_04CubicChartCentered *)
Int[(x_-r_)/Sqrt[(lead_*(x_-r_))*((x_-al_)^2+be_^2)], x_Symbol] :=
  With[{len = Sqrt[(r-al)^2+be^2]},
    With[{dir = lead/Abs[lead]},
      With[{q = dir*len},
        With[{g = Sqrt[Abs[lead]*(len^2*len)]},
          With[{k = (1-(dir*(r-al))/len)/2},
            Dist[q^2/g,Subst[Int[(2*x^2)/Sqrt[(1+x^2)^2-4*k*x^2],x],x,Sqrt[(x-r)/q]],x]]]]]] /;
  FreeQ[{lead,r,al,be},x] && NeQ[be,0]

(* integration.rubiExtension01_02_02_04CubicChartPole *)
Int[1/((x_-v_)*Sqrt[(lead_*(x_-r_))*((x_-al_)^2+be_^2)]), x_Symbol] :=
  With[{len = Sqrt[(r-al)^2+be^2]},
    With[{dir = lead/Abs[lead]},
      With[{q = dir*len},
        With[{g = Sqrt[Abs[lead]*(len^2*len)]},
          With[{k = (1-(dir*(r-al))/len)/2},
            Dist[1/g,Subst[Int[2/((x^2-(v-r)/q)*Sqrt[(1+x^2)^2-4*k*x^2]),x],x,Sqrt[(x-r)/q]],x]]]]]] /;
  FreeQ[{lead,r,al,be,v},x] && NeQ[be,0] && NeQ[v,r]

(* The square substitution can leave a quadratic with a linear term.
   Rationalize before dispatching to the ordinary rational terminal. *)

(* integration.rubiExtension01_02_02_04LinearQuadraticConicReal *)
Int[r_.*(a_.+b_.*x_+c_.*x_^2)^p_, x_Symbol] :=
  With[{rho = Sqrt[c]},
    With[{den = b+2*rho*x},
      With[{u = (x^2-a)/den},
        Subst[Int[(2*(ReplaceAll[r,Rule[x,u]]*(a+b*u+c*u^2)^(p+1/2)))/den,x],x,rho*x+Sqrt[a+b*x+c*x^2]]]]] /;
  FreeQ[{a,b,c,p},x] && RationalFunctionQ[r,x] && IntegerQ[p+1/2] && NeQ[b^2-4*a*c,0] && GeQ[c,0]

(* integration.rubiExtension01_02_02_04LinearQuadraticConicComplex *)
Int[r_.*(a_.+b_.*x_+c_.*x_^2)^p_, x_Symbol] :=
  With[{rho = Sqrt[c]},
    With[{den = b+2*rho*x},
      With[{u = (x^2-a)/den},
        Subst[Int[(2*(ReplaceAll[r,Rule[x,u]]*(a+b*u+c*u^2)^(p+1/2)))/den,x],x,rho*x+Sqrt[a+b*x+c*x^2]]]]] /;
  FreeQ[{a,b,c,p},x] && RationalFunctionQ[r,x] && IntegerQ[p+1/2] && NeQ[b^2-4*a*c,0]
