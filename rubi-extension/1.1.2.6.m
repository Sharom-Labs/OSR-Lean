(* Extends Rubi 1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/
   1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m.
   These rules are not part of released Rubi. *)

(* Fallback after the released rules; the unconditional Unintegrable rule follows. *)
(* Collect proportional factors without splitting a principal power across a cut. *)
(* integration.rubiExtension01_01_02CollectWeightedBinomialPole *)
Int[(g_.*x_)^m_.*(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  Dist[(b/d)^p,Int[(g*x)^m*(c+d*x^2)^(q+p)*(e+f*x^2)^r,x],x] /;
  FreeQ[{a,b,c,d,e,f,g,m,p,q,r},x] &&
  NeQ[d,0] && (IntegerQ[p] || GtQ[b/d,0]) && EqQ[b*c-a*d,0]

(* Second kind on an ordered real exterior component, before pole raising. *)
(* integration.rubiExtension01_01_02ThreeBinomialOrderedSecondKind *)
Int[x_^2*(a_+b_.*x_^2)^(-3/2)*(c_+d_.*x_^2)^(-1/2)*(e_+f_.*x_^2)^(-1/2),x_Symbol] :=
  With[{delta=a*f-b*e,theta=b*c-a*d,gamma=c*f-d*e},
    With[{ell=theta/gamma},
      (x/Sqrt[x^2])*EllipticE[ArcSin[Sqrt[ell]*Sqrt[e+f*x^2]/Sqrt[a+b*x^2]],a/(e*ell)]/
        ((delta/(-e))*Sqrt[(-e)*theta])]] /;
  FreeQ[{a,b,c,d,e,f},x] && LtQ[e,0] && GtQ[a*f-b*e,0] && GtQ[b*c-a*d,0]

(* Reduce a negative monomial order at a binomial pole. *)
(* integration.rubiExtension01_01_02RaiseWeightAtBinomialPole *)
Int[x_^m_*(a_.+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  Dist[1/a,Int[x^m*(a+b*x^2)^(p+1)*(c+d*x^2)^q*(e+f*x^2)^r,x] -
    Dist[b,Int[x^(m+2)*(a+b*x^2)^p*(c+d*x^2)^q*(e+f*x^2)^r,x],x],x] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && LeQ[m,-2] && NeQ[a,0] && LeQ[p,-1]

(* Reduce a positive monomial order at a binomial pole. *)
(* integration.rubiExtension01_01_02LowerWeightAtBinomialPole *)
Int[x_^m_*(a_.+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  Dist[1/b,Int[x^(m-2)*(a+b*x^2)^(p+1)*(c+d*x^2)^q*(e+f*x^2)^r,x] -
    Dist[a,Int[x^(m-2)*(a+b*x^2)^p*(c+d*x^2)^q*(e+f*x^2)^r,x],x],x] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && GeQ[m,2] && NeQ[b,0] && LeQ[p,-1]

(* integration.rubiExtension01_01_02RaiseQuadraticPole *)
Int[x_^m_.*(a_+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{u=a+b*x^2, delta=b*c-a*d, gamma=b*e-a*f},
    With[{v=delta+d*u, w=gamma+f*u, k=-2*a*(p+1)*delta*gamma},
      With[{rem=((m+1)+2*(p+1))*(v*w)-2*a*(p+1)*((d*gamma+f*delta)+d*f*u)+
                2*(u-a)*(d*(q+1)*w+f*(r+1)*v)},
        Dist[b^2/k,x^(m+1)*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*(e+f*x^2)^(r+1),x] +
        Dist[-1/k,Int[ExpandIntegrand[x^m*(a+b*x^2)^(p+1)*(c+d*x^2)^q*(e+f*x^2)^r,rem,x],x],x]]]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && LtQ[p,-1] &&
  NeQ[b,0] && NeQ[a,0] && NeQ[b*c-a*d,0] && NeQ[b*e-a*f,0]

(* Raise a pole at zero after collecting zero-intercept factors into x^m. *)
(* integration.rubiExtension01_01_02RaiseMonomialPole *)
Int[x_^m_*(a_+b_.*x_^2)^p_.*(c_+d_.*x_^2)^q_.*(e_+f_.*x_^2)^r_.,x_Symbol] :=
  With[{u=a+b*x^2,v=c+d*x^2,w=e+f*x^2,k=(m+1)*a*c*e},
    With[{rem=(m+1)*((b*v*w+a*d*w)+a*c*f)+2*((b*(p+1)*v*w+d*(q+1)*u*w)+f*(r+1)*u*v)},
      Dist[1/k,x^(m+1)*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*(e+f*x^2)^(r+1),x] +
      Dist[-1/k,Int[ExpandIntegrand[x^(m+2)*(a+b*x^2)^p*(c+d*x^2)^q*(e+f*x^2)^r,rem,x],x],x]]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && LtQ[m,-1] && NeQ[a,0] && NeQ[c,0] && NeQ[e,0]

(* Rational chart for one half-order factor. The inner variable is local to Subst. *)
(* integration.rubiExtension01_01_02QuadraticConic *)
Int[x_^m_.*(a_+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{den=1-b*x^2},
    With[{back=2*Sqrt[a]*x/den},
      Subst[Int[ExpandIntegrand[(2/den)*back^m*(a+b*back^2)^(p+1/2)*(c+d*back^2)^q*(e+f*back^2)^r,x],x],
        x,x/(Sqrt[a+b*x^2]+Sqrt[a])]]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && GtQ[a,0] && IntegerQ[m] && IntegerQ[p+1/2] && IntegerQ[q] && IntegerQ[r]

(* First kind, with the positive square-root scale and amplitude signed by x. *)
(* integration.rubiExtension01_01_02ThreeBinomialFirstKind *)
Int[1/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  With[{alpha=b/a,beta=d/c,gamma=f/e},
    EllipticF[ArcSin[Sqrt[gamma-alpha]*x/Sqrt[1+gamma*x^2]],(gamma-beta)/(gamma-alpha)]/
      (Sqrt[gamma-alpha]*Sqrt[a]*Sqrt[c]*Sqrt[e])] /;
  FreeQ[{a,b,c,d,e,f},x] && GtQ[a,0] && GtQ[c,0] && GtQ[e,0] && GtQ[f/e,b/a] && (GtQ[d/c,0] || LeQ[d/c,0])

(* First kind on an ordered real exterior component. *)
(* integration.rubiExtension01_01_02ThreeBinomialOrderedFirstKind *)
Int[1/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  With[{theta=b*c-a*d,gamma=c*f-d*e},
    With[{ell=theta/gamma},
      (x/Sqrt[x^2])*EllipticF[ArcSin[Sqrt[ell]*Sqrt[e+f*x^2]/Sqrt[a+b*x^2]],a/(e*ell)]/
        Sqrt[(-e)*theta]]] /;
  FreeQ[{a,b,c,d,e,f},x] && LtQ[e,0] && GtQ[a*f-b*e,0] && GtQ[b*c-a*d,0]

(* A second-kind residual, written without dividing by the elliptic parameter. *)
(* integration.rubiExtension01_01_02ThreeBinomialSecondKind *)
Int[(a_+b_.*x_^2)^(-1/2)*(c_+d_.*x_^2)^(1/2)*(e_+f_.*x_^2)^(-3/2),x_Symbol] :=
  With[{alpha=b/a,beta=d/c,gamma=f/e},
    (c/e)*EllipticE[ArcSin[Sqrt[gamma-alpha]*x/Sqrt[1+gamma*x^2]],(gamma-beta)/(gamma-alpha)]/
      (Sqrt[gamma-alpha]*Sqrt[a]*Sqrt[c]*Sqrt[e])] /;
  FreeQ[{a,b,c,d,e,f},x] && GtQ[a,0] && GtQ[c,0] && GtQ[e,0] && GtQ[f/e,b/a] && (GtQ[d/c,0] || LeQ[d/c,0])

(* The third-kind contribution of the pole above infinity. *)
(* integration.rubiExtension01_01_02ThreeBinomialInfinityPole *)
Int[x_^2/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  With[{alpha=b/a,beta=d/c,gamma=f/e},
    With[{phi=ArcSin[Sqrt[gamma-alpha]*x/Sqrt[1+gamma*x^2]],k=(gamma-beta)/(gamma-alpha)},
      (EllipticPi[gamma/(gamma-alpha),phi,k]-EllipticF[phi,k])/
        (Sqrt[gamma-alpha]*Sqrt[a]*Sqrt[c]*Sqrt[e]*gamma)]] /;
  FreeQ[{a,b,c,d,e,f},x] && GtQ[a,0] && GtQ[c,0] && GtQ[e,0] && GtQ[f/e,b/a] &&
    (GtQ[d/c,0] || LeQ[d/c,0]) && NeQ[f,0]

(* Real exterior chart: the negative intercept supplies the branch endpoint. *)
(* integration.rubiExtension01_01_02ThreeBinomialExteriorPole *)
Int[x_^2/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  With[{left=f-e*(b/a),right=c*f-e*d},
    (-e/f)*EllipticPi[left/f,ArcSin[Sqrt[e+f*x^2]/(Sqrt[left]*x)],c*left/right]/
      (Sqrt[a]*Sqrt[right])] /;
  FreeQ[{a,b,c,d,e,f},x] && GtQ[a,0] && LtQ[e,0] && GtQ[c*f-e*d,0]

(* Real exterior chart with ordered branch differences, including three negative intercepts. *)
(* integration.rubiExtension01_01_02ThreeBinomialOrderedPole *)
Int[x_^2/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  With[{delta=a*f-b*e,theta=b*c-a*d,gamma=c*f-d*e},
    With[{ell=theta/gamma},
      With[{phi=ArcSin[Sqrt[ell]*Sqrt[e+f*x^2]/Sqrt[a+b*x^2]],k=a/(e*ell),n=b/(f*ell)},
        (x/Sqrt[x^2])*((delta/f)*EllipticPi[n,phi,k]-a*EllipticF[phi,k])/(b*Sqrt[(-e)*theta])]]] /;
  FreeQ[{a,b,c,d,e,f},x] && LtQ[e,0] && NeQ[b,0] && GtQ[a*f-b*e,0] && GtQ[b*c-a*d,0]

(* The same moment for coefficients of any sign, also symbolic ones, by one substitution. The normalized
   radicands have intercept 1. *)
(* integration.rubiExtension01_01_02ThreeBinomialPoleComplex *)
Int[x_^2/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  a*Sqrt[c+d*x^2]*Sqrt[a*(e+f*x^2)/(e*(a+b*x^2))]/(c*Sqrt[e+f*x^2]*Sqrt[a*(c+d*x^2)/(c*(a+b*x^2))])*
    Subst[Int[x^2/((1-b*x^2)*Sqrt[1-(b*c-a*d)*x^2/c]*Sqrt[1-(b*e-a*f)*x^2/e]),x],x,x/Sqrt[a+b*x^2]] /;
  FreeQ[{a,b,c,d,e,f},x] && NeQ[a,0] && NeQ[c,0] && NeQ[e,0]

(* Its real reading: the quotients of the radicands stay positive whatever the signs of the intercepts are. *)
(* integration.rubiExtension01_01_02ThreeBinomialPoleReal *)
Int[x_^2/(Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]*Sqrt[e_+f_.*x_^2]),x_Symbol] :=
  Sqrt[c+d*x^2]*Sqrt[(e+f*x^2)/(a+b*x^2)]/(Sqrt[e+f*x^2]*Sqrt[(c+d*x^2)/(a+b*x^2)])*
    Subst[Int[x^2/((1-b*x^2)*Sqrt[c/a+(d-b*c/a)*x^2]*Sqrt[e/a+(f-b*e/a)*x^2]),x],x,x/Sqrt[a+b*x^2]] /;
  FreeQ[{a,b,c,d,e,f},x] && NeQ[a,0]

(* Raise a higher pole after expanding the rational part of a weighted product. *)
(* integration.rubiExtension01_01_02RaiseWeightedQuadraticPole *)
Int[(g_.*x_)^m_.*(a_+b_.*x_^2)^p_,x_Symbol] :=
  With[{k=-2*a*(p+1)},
    Dist[1/k,x*(g*x)^m*(a+b*x^2)^(p+1),x] +
    Dist[-(1/k)*((m+1)+2*(p+1)),Int[(g*x)^m*(a+b*x^2)^(p+1),x],x]] /;
  FreeQ[{a,b,g,m,p},x] && LtQ[p,-1] && NeQ[a,0]

(* Weighted polynomial or zero-pole term from the rational split. *)
(* integration.rubiExtension01_01_02WeightedMonomial *)
Int[(g_.*x_)^m_*x_^n_.,x_Symbol] :=
  x*((g*x)^m*x^n)/(m+n+1) /;
  FreeQ[{g,m,n},x] && NeQ[m+n+1,0]

(* Split a pair of distinct finite poles and leave the third exponent alone. *)
(* integration.rubiExtension01_01_02SplitWeightedQuadraticPoles *)
Int[(g_.*x_)^m_.*(e_.+f_.*x_^2)^r_.*(a_.+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_,x_Symbol] :=
  Dist[1/(a*d-b*c),
    Dist[d,Int[(g*x)^m*(e+f*x^2)^r*(a+b*x^2)^(p+1)*(c+d*x^2)^q,x],x] -
    Dist[b,Int[(g*x)^m*(e+f*x^2)^r*(a+b*x^2)^p*(c+d*x^2)^(q+1),x],x],x] /;
  FreeQ[{a,b,c,d,e,f,g,m,p,q,r},x] && ILtQ[p,0] && ILtQ[q,0] && NeQ[a*d-b*c,0]

(* Continue the same split once the third factor has disappeared. *)
(* integration.rubiExtension01_01_02SplitWeightedTwoQuadraticPoles *)
Int[(g_.*x_)^m_.*(a_.+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_,x_Symbol] :=
  Dist[1/(a*d-b*c),
    Dist[d,Int[(g*x)^m*(a+b*x^2)^(p+1)*(c+d*x^2)^q,x],x] -
    Dist[b,Int[(g*x)^m*(a+b*x^2)^p*(c+d*x^2)^(q+1),x],x],x] /;
  FreeQ[{a,b,c,d,g,m,p,q},x] && ILtQ[p,0] && ILtQ[q,0] && NeQ[a*d-b*c,0]

(* Separate the affine numerator of a single weighted quadratic. *)
(* integration.rubiExtension01_01_02SplitWeightedQuadraticNumerator *)
Int[(g_.*x_)^m_.*(A_.+B_.*x_^2)*(a_.+b_.*x_^2)^p_.,x_Symbol] :=
  Dist[1/b,
    Dist[A*b-B*a,Int[(g*x)^m*(a+b*x^2)^p,x],x] +
    Dist[B,Int[(g*x)^m*(a+b*x^2)^(p+1),x],x],x] /;
  FreeQ[{a,b,A,B,g,m,p},x] && NeQ[b,0] && NeQ[B,0]

(* Slope chart when the positive-intercept rational chart does not apply. *)
(* integration.rubiExtension01_01_02QuadraticConicSlope *)
Int[x_^m_.*(a_+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{back=(x-a/x)/(2*Sqrt[b])},
    Subst[Int[ExpandIntegrand[back^m*(a+b*back^2)^(p+1/2)*(c+d*back^2)^q*(e+f*back^2)^r/(Sqrt[b]*x),x],x],
      x,Sqrt[a+b*x^2]+Sqrt[b]*x]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && GtQ[b,0] && NeQ[a,0] && IntegerQ[m] && IntegerQ[p+1/2] && IntegerQ[q] && IntegerQ[r]

(* Transfer one positive binomial power to the polynomial weight. *)
(* integration.rubiExtension01_01_02LowerWeightedBinomialOrder *)
Int[x_^m_.*(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  Dist[a,Int[x^m*(a+b*x^2)^(p-1)*(c+d*x^2)^q*(e+f*x^2)^r,x],x] +
  Dist[b,Int[x^(m+2)*(a+b*x^2)^(p-1)*(c+d*x^2)^q*(e+f*x^2)^r,x],x] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && GeQ[p,1/2]

(* Lower the degree at infinity without introducing a pole at zero. *)
(* integration.rubiExtension01_01_02LowerMonomialDegree *)
Int[x_^m_*(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{h=m-5,A=2*(p+1),B=2*(q+1),C=2*(r+1),k=b*d*f*((m+1)+2*(p+q+r))},
    With[{c0=h*a*c*e,c1=(h+A)*b*c*e+(h+B)*a*d*e+(h+C)*a*c*f,
          c2=(h+A+B)*b*d*e+(h+A+C)*b*c*f+(h+B+C)*a*d*f},
      Dist[1/k,x^h*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*(e+f*x^2)^(r+1),x] +
      Dist[-1/k,Int[ExpandIntegrand[x^(m-6)*(a+b*x^2)^p*(c+d*x^2)^q*(e+f*x^2)^r,
                                   c0+c1*x^2+c2*x^4,x],x],x]]] /;
  FreeQ[{a,b,c,d,e,f,m,p,q,r},x] && GeQ[m,6] && NeQ[b*d*f,0] && NeQ[(m+1)+2*(p+q+r),0]

(* Close the quartic moment when the ordered exterior chart applies. *)
(* integration.rubiExtension01_01_02ThreeBinomialOrderedFourthMoment *)
Int[x_^4*(a_.+b_.*x_^2)^(-1/2)*(c_.+d_.*x_^2)^(-1/2)*(e_.+f_.*x_^2)^(-1/2),x_Symbol] :=
  With[{delta=a*f-b*e,theta=b*c-a*d,gamma=c*f-d*e,sgn=x/Sqrt[x^2],
        sheet=Sqrt[a+b*x^2]*Sqrt[c+d*x^2]*Sqrt[e+f*x^2]},
    With[{ell=theta/gamma,sc=Sqrt[(-e)*theta]},
      With[{phi=ArcSin[Sqrt[ell]*Sqrt[e+f*x^2]/Sqrt[a+b*x^2]],k=a/(e*ell),n=b/(f*ell)},
        With[{f0=sgn*EllipticF[phi,k]/sc,
              p2=sgn*((delta/f)*EllipticPi[n,phi,k]-a*EllipticF[phi,k])/(b*sc),
              e2=sgn*EllipticE[phi,k]/((delta/(-e))*sc)},
          (b*(x*sheet/(a+b*x^2))-(b*c*e)*f0-(b*(c*f+d*e)+a*d*f)*p2-(delta*theta)*e2)/(2*b*d*f)]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && LtQ[e,0] && NeQ[b,0] && NeQ[d,0] && GtQ[a*f-b*e,0] && GtQ[b*c-a*d,0]

(* No negative monomial residual is introduced at quartic weight. *)
(* integration.rubiExtension01_01_02ThreeBinomialFourthMoment *)
Int[x_^4*(a_.+b_.*x_^2)^(-1/2)*(c_.+d_.*x_^2)^(-1/2)*(e_.+f_.*x_^2)^(-1/2),x_Symbol] :=
  With[{k=2*b*d*f,c0=e*b*c,c2=f*(b*c+a*d)+e*b*d},
    Dist[f/k,x*(a+b*x^2)^(1/2)*(c+d*x^2)^(1/2)*(e+f*x^2)^(-1/2),x] +
    Dist[-1/k,Int[ExpandIntegrand[(a+b*x^2)^(-1/2)*(c+d*x^2)^(-1/2)*(e+f*x^2)^(-1/2),
                                  c0+c2*x^2,x],x],x] +
    Dist[-e*(a*f-b*e)/k,Int[(a+b*x^2)^(-1/2)*(c+d*x^2)^(1/2)*(e+f*x^2)^(-3/2),x],x]] /;
  FreeQ[{a,b,c,d,e,f},x] && NeQ[2*b*d*f,0]
