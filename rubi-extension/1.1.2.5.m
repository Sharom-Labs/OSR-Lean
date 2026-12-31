(* Extends Rubi 1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/
   1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m.
   These rules are not part of released Rubi. *)

(* Collect proportional factors without splitting a principal power across a cut. *)
(* integration.rubiExtension01_01_02CollectUnweightedBinomialPole *)
Int[(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  Dist[(b/d)^p,Int[(c+d*x^2)^(q+p)*(e+f*x^2)^r,x],x] /;
  FreeQ[{a,b,c,d,e,f,p,q,r},x] &&
  NeQ[d,0] && (IntegerQ[p] || GtQ[b/d,0]) && EqQ[b*c-a*d,0]

(* Separate two integer poles beside any third power, one order at a time. *)
(* integration.rubiExtension01_01_02SplitThreeBinomialPoles *)
Int[(e_.+f_.*x_^2)^r_.*(a_.+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_,x_Symbol] :=
  Dist[1/(a*d-b*c),
    Dist[d,Int[(e+f*x^2)^r*(a+b*x^2)^(p+1)*(c+d*x^2)^q,x],x] -
    Dist[b,Int[(e+f*x^2)^r*(a+b*x^2)^p*(c+d*x^2)^(q+1),x],x],x] /;
  FreeQ[{a,b,c,d,e,f,p,q,r},x] && ILtQ[p,0] && ILtQ[q,0] && NeQ[a*d-b*c,0]

(* Third-kind terminal on the common slit chart of the two radicals. *)
(* integration.rubiExtension01_01_02TwoBinomialFinitePole *)
Int[1/((e_.+f_.*x_^2)*Sqrt[a_+b_.*x_^2]*Sqrt[c_+d_.*x_^2]),x_Symbol] :=
  With[{alpha=b/a,gamma=d/c,delta=f/e},
    With[{phi=ArcSin[Sqrt[gamma-alpha]*x/Sqrt[1+gamma*x^2]],k=gamma/(gamma-alpha)},
      (gamma*EllipticF[phi,k]-delta*EllipticPi[(gamma-delta)/(gamma-alpha),phi,k])/
        (Sqrt[gamma-alpha]*Sqrt[a]*Sqrt[c]*e*(gamma-delta))]] /;
  FreeQ[{a,b,c,d,e,f},x] && GtQ[a,0] && GtQ[c,0] && GtQ[d/c,b/a] && NeQ[d/c,f/e] &&
    (GeQ[f/e,b/a] || GeQ[f/e,0]) && (GeQ[d/c,f/e] || LeQ[f/e,0])

(* Close a simple branch pole directly on the ordered exterior chart. *)
(* integration.rubiExtension01_01_02ThreeBinomialOrderedBranchPole *)
Int[(a_.+b_.*x_^2)^(-3/2)*(c_.+d_.*x_^2)^(-1/2)*(e_.+f_.*x_^2)^(-1/2),x_Symbol] :=
  With[{delta=a*f-b*e,theta=b*c-a*d,gamma=c*f-d*e,sgn=x/Sqrt[x^2]},
    With[{ell=theta/gamma,sc=Sqrt[(-e)*theta]},
      With[{phi=ArcSin[Sqrt[ell]*Sqrt[e+f*x^2]/Sqrt[a+b*x^2]],k=a/(e*ell)},
        (sgn*EllipticF[phi,k]/sc-b*(sgn*EllipticE[phi,k]/((delta/(-e))*sc)))/a]]] /;
  FreeQ[{a,b,c,d,e,f},x] && LtQ[e,0] && GtQ[a*f-b*e,0] && GtQ[b*c-a*d,0] && NeQ[a,0]

(* Split an unweighted pole of order three halves into first and second kind. *)
(* integration.rubiExtension01_01_02SplitThreeBinomialSecondKind *)
Int[(a_.+b_.*x_^2)^(-1/2)*(c_.+d_.*x_^2)^(-1/2)*(e_.+f_.*x_^2)^(-3/2),x_Symbol] :=
  Dist[1/(c*f-d*e),
    Dist[f,Int[(a+b*x^2)^(-1/2)*(c+d*x^2)^(1/2)*(e+f*x^2)^(-3/2),x],x] -
    Dist[d,Int[(a+b*x^2)^(-1/2)*(c+d*x^2)^(-1/2)*(e+f*x^2)^(-1/2),x],x],x] /;
  FreeQ[{a,b,c,d,e,f},x] && NeQ[c*f-d*e,0]

(* Rational chart for one half-order factor. The inner variable is local to Subst. *)
(* integration.rubiExtension01_01_02UnweightedQuadraticConic *)
Int[(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{den=1-b*x^2},
    With[{back=2*Sqrt[a]*x/den},
      Subst[Int[ExpandIntegrand[(2/den)*(a+b*back^2)^(p+1/2)*(c+d*back^2)^q*(e+f*back^2)^r,x],x],
        x,x/(Sqrt[a+b*x^2]+Sqrt[a])]]] /;
  FreeQ[{a,b,c,d,e,f,p,q,r},x] && GtQ[a,0] && IntegerQ[p+1/2] && IntegerQ[q] && IntegerQ[r]

(* Slope chart when the positive-intercept rational chart does not apply. *)
(* integration.rubiExtension01_01_02UnweightedQuadraticConicSlope *)
Int[(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{back=(x-a/x)/(2*Sqrt[b])},
    Subst[Int[ExpandIntegrand[(a+b*back^2)^(p+1/2)*(c+d*back^2)^q*(e+f*back^2)^r/(Sqrt[b]*x),x],x],
      x,Sqrt[a+b*x^2]+Sqrt[b]*x]] /;
  FreeQ[{a,b,c,d,e,f,p,q,r},x] && GtQ[b,0] && NeQ[a,0] && IntegerQ[p+1/2] && IntegerQ[q] && IntegerQ[r]

(* Transfer one positive binomial power to the polynomial weight. *)
(* integration.rubiExtension01_01_02LowerUnweightedBinomialOrder *)
Int[(a_.+b_.*x_^2)^p_.*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  Dist[a,Int[(a+b*x^2)^(p-1)*(c+d*x^2)^q*(e+f*x^2)^r,x],x] +
  Dist[b,Int[x^2*(a+b*x^2)^(p-1)*(c+d*x^2)^q*(e+f*x^2)^r,x],x] /;
  FreeQ[{a,b,c,d,e,f,p,q,r},x] && GeQ[p,1/2]

(* Raise a pole on a literal unweighted product, without a missing x^m factor. *)
(* integration.rubiExtension01_01_02RaiseUnweightedQuadraticPole *)
Int[(a_+b_.*x_^2)^p_*(c_.+d_.*x_^2)^q_.*(e_.+f_.*x_^2)^r_.,x_Symbol] :=
  With[{u=a+b*x^2,delta=b*c-a*d,gamma=b*e-a*f},
    With[{v=delta+d*u,w=gamma+f*u,k=-2*a*(p+1)*delta*gamma},
      With[{rem=(1+2*(p+1))*(v*w)-2*a*(p+1)*((d*gamma+f*delta)+d*f*u)+
                2*(u-a)*(d*(q+1)*w+f*(r+1)*v)},
        Dist[b^2/k,x*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*(e+f*x^2)^(r+1),x] +
        Dist[-1/k,Int[ExpandIntegrand[(a+b*x^2)^(p+1)*(c+d*x^2)^q*(e+f*x^2)^r,rem,x],x],x]]]] /;
  FreeQ[{a,b,c,d,e,f,p,q,r},x] && LtQ[p,-1] &&
  NeQ[b,0] && NeQ[a,0] && NeQ[b*c-a*d,0] && NeQ[b*e-a*f,0]
