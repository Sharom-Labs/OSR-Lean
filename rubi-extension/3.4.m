(* Extends 3.4 u (a+b log(c (d+e x^m)^n))^p.m and
   3.3 u (a+b log(c (d+e x)^n))^p.m. These rules are not part of released Rubi.
   Try after productive weighted-log rules and before the corresponding
   fallbacks. The ledger records the local principal-value domains. *)

(* integration.rubiExtension03_04Homogeneous *)
Int[x_^m_.*(g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(v_.*x_^2)^p_.]),x_Symbol] :=
  With[{L=a+b*Log[c*(v*x^2)^p],n=m+1+2*r},
    x^(m+1)*(g*x^2)^r*(L-2*b*p/n)/n] /;
  FreeQ[{g,r,a,b,c,v,p},x] && IntegerQ[m] && NeQ[g,0] && NeQ[m+1+2*r,0]

(* integration.rubiExtension03_04HomogeneousLogSquare *)
Int[x_^m_.*(g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(v_.*x_^2)^p_.]),x_Symbol] :=
  x^(m+1)*(g*x^2)^r*(a+b*Log[c*(v*x^2)^p])^2/(4*b*p) /;
  FreeQ[{g,r,a,b,c,v,p},x] && IntegerQ[m] && EqQ[m+1+2*r,0] && NeQ[b*p,0]

(* integration.rubiExtension03_04LowerXOrder *)
Int[x_^m_.*(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.]),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    (x^(m-1)*q^(r+1)*L - (m-1)*f*Int[x^(m-2)*q^r*L,x] -
      2*b*p*g*Int[x^m*q^r,x])/(g*(m+2*r+1))] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && IGtQ[m,1] && EqQ[u*g-v*f,0] && NeQ[g*(m+2*r+1),0]

(* integration.rubiExtension03_04RaiseXOrder *)
Int[x_^m_.*(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.]),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    (x^(m+1)*q^(r+1)*L - (m+2*r+3)*g*Int[x^(m+2)*q^r*L,x] -
      2*b*p*g*Int[x^(m+2)*q^r,x])/((m+1)*f)] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && ILtQ[m,-1] && EqQ[u*g-v*f,0] && NeQ[f,0]

(* integration.rubiExtension03_04FirstXOrder *)
Int[x_*(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.]),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    q^(r+1)*(L-b*p/(r+1))/(2*g*(r+1))] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[g*(r+1),0]

(* integration.rubiExtension03_04LowerQuadraticOrderEvenBase *)
Int[(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.]),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    (x*q^r*L + 2*r*f*Int[q^(r-1)*L,x] -
      2*b*p*(Int[q^r,x]-f*Int[q^(r-1),x]))/(1+2*r)] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && IGtQ[r-1/2,-1]

(* integration.rubiExtension03_04RaiseQuadraticOrderEvenBase *)
Int[(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.]),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    ((1+2*(r+1))*Int[q^(r+1)*L,x] - x*q^(r+1)*L +
      2*b*p*(Int[q^(r+1),x]-f*Int[q^r,x]))/(2*(r+1)*f)] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && ILtQ[r+1/2,0] && NeQ[f,0]

(* integration.rubiExtension03_04LowerQuadraticOrderReciprocalBase *)
Int[(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/x_,x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    (q^r*L + 2*r*f*Int[x^(-1)*q^(r-1)*L,x] -
      2*b*p*(Int[x^(-1)*q^r,x]-f*Int[x^(-1)*q^(r-1),x]))/(0+2*r)] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && IGtQ[r-1/2,-1]

(* integration.rubiExtension03_04RaiseQuadraticOrderReciprocalBase *)
Int[(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/x_,x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    ((0+2*(r+1))*Int[x^(-1)*q^(r+1)*L,x] - q^(r+1)*L +
      2*b*p*(Int[x^(-1)*q^(r+1),x]-f*Int[x^(-1)*q^r,x]))/(2*(r+1)*f)] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && ILtQ[r+1/2,0] && NeQ[f,0]

(* integration.rubiExtension03_04ArcsinhBasePositiveQuadratic *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{A=ArcSinh[Sqrt[g]*x/Sqrt[f]],L=a+b*Log[c*(u+v*x^2)^p]},
    With[{z=-Exp[-2*A]},
      (A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/Sqrt[g]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && GtQ[f,0] && GtQ[g,0]

(* integration.rubiExtension03_04ArctanhBaseInward *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(x_*Sqrt[f_.+g_.*x_^2]),x_Symbol] :=
  With[{y=Sqrt[f+g*x^2]/Sqrt[f],L=a+b*Log[c*(u+v*x^2)^p]},
    (-(L-2*b*p*Log[y])*ArcTanh[y]-b*p*(PolyLog[2,1-y]+Log[y]*Log[1+y]+PolyLog[2,-y]))/Sqrt[f]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && GtQ[f,0] && LtQ[g,0]

(* integration.rubiExtension03_04ArctanhBaseOutward *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(x_*Sqrt[f_.+g_.*x_^2]),x_Symbol] :=
  With[{y=Sqrt[f+g*x^2]/Sqrt[f],L=a+b*Log[c*(u+v*x^2)^p]},
    (-(L-2*b*p*Log[y])*ArcTanh[1/y]-b*p*(PolyLog[2,1-y]+Log[y]*Log[1+y]+PolyLog[2,-y]))/Sqrt[f]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && GtQ[f,0] && GtQ[g,0]

(* integration.rubiExtension03_04ExteriorArcsinhBase *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{A=ArcSinh[Sqrt[f+g*x^2]/Sqrt[-f]],L=a+b*Log[c*(u+v*x^2)^p]},
    With[{z=Exp[-2*A]},
      x*(A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/Sqrt[g*x^2]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && LtQ[f,0] && NeQ[g,0]

(* integration.rubiExtension03_04FirstXOrderPole *)
Int[x_*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(f_.+g_.*x_^2),x_Symbol] :=
  (a+b*Log[c*(u+v*x^2)^p])^2/(4*b*p*g) /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[b*p*g,0]

(* integration.rubiExtension03_04RaiseQuadraticOrderAtXResonance *)
Int[x_^m_.*(f_.+g_.*x_^2)^r_.*(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.]),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    (2*Int[x^m*q^(r+1)*L,x] - x^(m+1)*q^(r+1)*L +
      2*b*p*(Int[x^m*q^(r+1),x]-f*Int[x^m*q^r,x]))/(2*(r+1)*f)] /;
  FreeQ[{f,g,r,a,b,c,u,v,p},x] && IGtQ[m,1] && EqQ[u*g-v*f,0] && EqQ[m+2*r+1,0] && NeQ[f,0]

(* integration.rubiExtension03_04AffinePowerLogParts *)
Int[(e_.+h_.*x_)^m_*(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.]),x_Symbol] :=
  With[{Q=f+g*x^2,L=a+b*Log[c*(f+g*x^2)^p]},
    ((e+h*x)^(m+1)*L-2*b*p*g*Int[(e+h*x)^(m+1)*x/Q,x])/(h*(m+1))] /;
  FreeQ[{a,b,c,e,f,g,h,p},x] && IntegerQ[m] && NeQ[h*(m+1),0]

(* integration.rubiExtension03_04SimplePoleRealRoots *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],L=a+b*Log[c*(f+g*x^2)^p]},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q)},
      With[{s=Sqrt[(1-z)^2],v=Sqrt[(1-w)^2]},
        With[{mp=(1+z+s)/2,mm=(1+w+v)/2},
          With[{lp=Log[1-z/mp^2]+Log[mp],lm=Log[1-w/mm^2]+Log[mm],
            gp=-(1-z)*PolyLog[2,z/mp^2]/s+Log[mp]^2/2,
            gm=-(1-w)*PolyLog[2,w/mm^2]/v+Log[mm]^2/2},
            ((L-b*p*(lp+lm))*Log[Sqrt[(x-q)^2]]+b*p*(gp+gm))/h]]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && GtQ[-f/g,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleAtRoot *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,L=a+b*Log[c*(f+g*x^2)^p]},
    With[{z=(x-q)/(-q-q),ell=Log[Sqrt[(x-q)^2]]},
      With[{s=Sqrt[(1-z)^2]},
        With[{mp=(1+z+s)/2},
          With[{lp=Log[1-z/mp^2]+Log[mp],gp=-(1-z)*PolyLog[2,z/mp^2]/s+Log[mp]^2/2},
            ((L-b*p*lp)*ell-b*p*ell^2/2+b*p*gp)/h]]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[e*h,0] && EqQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleDoubleLogRoot *)
Int[(a_.+b_.*Log[c_.*(g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,L=a+b*Log[c*(g*x^2)^p]},
    With[{z=(x-q)/(-q),ell=Log[Sqrt[(x-q)^2]]},
      With[{s=Sqrt[(1-z)^2]},
        With[{mp=(1+z+s)/2},
          With[{lp=Log[1-z/mp^2]+Log[mp],gp=-(1-z)*PolyLog[2,z/mp^2]/s+Log[mp]^2/2},
            ((L-2*b*p*lp)*ell+2*b*p*gp)/h]]]]] /;
  FreeQ[{a,b,c,g,p,e,h},x] && NeQ[e*h,0]

(* integration.rubiExtension03_04SplitReciprocalPole *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(x_*(f_.+g_.*x_^2)),x_Symbol] :=
  With[{q=f+g*x^2,L=a+b*Log[c*(u+v*x^2)^p]},
    (Int[L/x,x]-g*Int[x*L/q,x])/f] /;
  FreeQ[{a,b,c,u,v,p,f,g},x] && EqQ[u*g-v*f,0] && NeQ[f,0]

(* integration.rubiExtension03_04CircularArcsinhPair *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{r=Sqrt[f],s=I*Sqrt[-g],L=a+b*Log[c*(u+v*x^2)^p]},
    With[{ap=ArcSinh[s/r*x],am=ArcSinh[-s/r*x]},
      With[{zp=-Exp[-2*ap],zm=-Exp[-2*am]},
        ((ap*(L-2*b*p*Log[1-zp])-b*p*ap^2+b*p*PolyLog[2,zp])/s+
          (am*(L-2*b*p*Log[1-zm])-b*p*am^2+b*p*PolyLog[2,zm])/(-s))/2]]] /;
  FreeQ[{a,b,c,u,v,p,f,g},x] && EqQ[u*g-v*f,0] && GtQ[f,0] && LtQ[g,0]

(* integration.rubiExtension03_04ExteriorArctanhPair *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(x_*Sqrt[f_.+g_.*x_^2]),x_Symbol] :=
  With[{r=I*Sqrt[-f],S=Sqrt[f+g*x^2],L=a+b*Log[c*(u+v*x^2)^p]},
    With[{yp=S/r,ym=S/(-r)},
      ((-(L-2*b*p*Log[yp])*ArcTanh[yp]-b*p*(PolyLog[2,1-yp]+Log[yp]*Log[1+yp]+PolyLog[2,-yp]))/r+
        (-(L-2*b*p*Log[ym])*ArcTanh[ym]-b*p*(PolyLog[2,1-ym]+Log[ym]*Log[1+ym]+PolyLog[2,-ym]))/(-r))/2]] /;
  FreeQ[{a,b,c,u,v,p,f,g},x] && EqQ[u*g-v*f,0] && LtQ[f,0]

(* integration.rubiExtension03_04SimplePoleConjugateRoots *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=I*Sqrt[f/g],L=a+b*Log[c*(f+g*x^2)^p]},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),ell=Log[Sqrt[(x-q)^2]]},
      ((L-b*p*(Log[1-z]+Log[1-w]))*ell-b*p*(PolyLog[2,z]+PolyLog[2,w]))/h]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && GtQ[f/g,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04EulerBaseChartPlusPlus *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{q=f+g*x^2,d0=u+v*x^2,r=Sqrt[f],k=Sqrt[g]},
    With[{s=Sqrt[q],w0=c*d0^p},
      With[{t0=(s+k*x)/r,z=-((s-k*x)/r)^2},
        ConditionalExpression[With[{A=Log[t0],L=a+b*Log[w0]},(A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/k],
            Unequal[q,0] && Less[Abs[Arg[q]],Pi] &&
            Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
            Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] &&
            Unequal[t0,0] && Less[Abs[Arg[t0]],Pi] && Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]

(* integration.rubiExtension03_04EulerBaseChartMinusPlus *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{q=f+g*x^2,d0=u+v*x^2,r=-Sqrt[f],k=Sqrt[g]},
    With[{s=Sqrt[q],w0=c*d0^p},
      With[{t0=(s+k*x)/r,z=-((s-k*x)/r)^2},
        ConditionalExpression[With[{A=Log[t0],L=a+b*Log[w0]},(A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/k],
            Unequal[q,0] && Less[Abs[Arg[q]],Pi] &&
            Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
            Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] &&
            Unequal[t0,0] && Less[Abs[Arg[t0]],Pi] && Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]

(* integration.rubiExtension03_04EulerBaseChartPlusMinus *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{q=f+g*x^2,d0=u+v*x^2,r=Sqrt[f],k=-Sqrt[g]},
    With[{s=Sqrt[q],w0=c*d0^p},
      With[{t0=(s+k*x)/r,z=-((s-k*x)/r)^2},
        ConditionalExpression[With[{A=Log[t0],L=a+b*Log[w0]},(A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/k],
            Unequal[q,0] && Less[Abs[Arg[q]],Pi] &&
            Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
            Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] &&
            Unequal[t0,0] && Less[Abs[Arg[t0]],Pi] && Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]

(* integration.rubiExtension03_04EulerBaseChartMinusMinus *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/Sqrt[f_.+g_.*x_^2],x_Symbol] :=
  With[{q=f+g*x^2,d0=u+v*x^2,r=-Sqrt[f],k=-Sqrt[g]},
    With[{s=Sqrt[q],w0=c*d0^p},
      With[{t0=(s+k*x)/r,z=-((s-k*x)/r)^2},
        ConditionalExpression[With[{A=Log[t0],L=a+b*Log[w0]},(A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/k],
            Unequal[q,0] && Less[Abs[Arg[q]],Pi] &&
            Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
            Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] &&
            Unequal[t0,0] && Less[Abs[Arg[t0]],Pi] && Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]

(* integration.rubiExtension03_04ArctanhDirectChart *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(x_*Sqrt[f_.+g_.*x_^2]),x_Symbol] :=
  With[{q=f+g*x^2,d0=u+v*x^2,r=Sqrt[f]},
    With[{y=Sqrt[q]/r,w0=c*d0^p},
      With[{w=y},
        ConditionalExpression[With[{L=a+b*Log[w0]},(-(L-2*b*p*Log[y])*ArcTanh[w]-b*p*(PolyLog[2,1-y]+Log[y]*Log[1+y]+PolyLog[2,-y]))/r],
          Unequal[x,0] && Unequal[q,0] && Less[Abs[Arg[q]],Pi] &&
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] &&
          Unequal[1-w,0] && Less[Abs[Arg[1-w]],Pi]]]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]

(* integration.rubiExtension03_04ArctanhReciprocalChart *)
Int[(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])/(x_*Sqrt[f_.+g_.*x_^2]),x_Symbol] :=
  With[{q=f+g*x^2,d0=u+v*x^2,r=Sqrt[f]},
    With[{y=Sqrt[q]/r,w0=c*d0^p},
      With[{w=1/y},
        ConditionalExpression[With[{L=a+b*Log[w0]},(-(L-2*b*p*Log[y])*ArcTanh[w]-b*p*(PolyLog[2,1-y]+Log[y]*Log[1+y]+PolyLog[2,-y]))/r],
          Unequal[x,0] && Unequal[q,0] && Less[Abs[Arg[q]],Pi] &&
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] &&
          Unequal[1-w,0] && Less[Abs[Arg[1-w]],Pi]]]]] /;
  FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]

(* integration.rubiExtension03_04SimplePoleChartDDPlus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=x-q,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-z],bc=Log[1-w],gb=-PolyLog[2,z],gc=-PolyLog[2,w]},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-w,0] && Less[Abs[Arg[1-w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartDDMinus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=q-x,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-z],bc=Log[1-w],gb=-PolyLog[2,z],gc=-PolyLog[2,w]},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-w,0] && Less[Abs[Arg[1-w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartDRPlus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=x-q,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-z],bc=Log[1-1/w]+Log[w],gb=-PolyLog[2,z],gc=PolyLog[2,1/w]+Log[w]^2/2},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-1/w,0] && Less[Abs[Arg[1-1/w]],Pi] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartDRMinus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=q-x,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-z],bc=Log[1-1/w]+Log[w],gb=-PolyLog[2,z],gc=PolyLog[2,1/w]+Log[w]^2/2},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-1/w,0] && Less[Abs[Arg[1-1/w]],Pi] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartRDPlus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=x-q,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-1/z]+Log[z],bc=Log[1-w],gb=PolyLog[2,1/z]+Log[z]^2/2,gc=-PolyLog[2,w]},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-1/z,0] && Less[Abs[Arg[1-1/z]],Pi] && Less[Abs[Arg[z]],Pi] &&
          Unequal[1-w,0] && Less[Abs[Arg[1-w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartRDMinus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=q-x,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-1/z]+Log[z],bc=Log[1-w],gb=PolyLog[2,1/z]+Log[z]^2/2,gc=-PolyLog[2,w]},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-1/z,0] && Less[Abs[Arg[1-1/z]],Pi] && Less[Abs[Arg[z]],Pi] &&
          Unequal[1-w,0] && Less[Abs[Arg[1-w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartRRPlus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=x-q,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-1/z]+Log[z],bc=Log[1-1/w]+Log[w],gb=PolyLog[2,1/z]+Log[z]^2/2,gc=PolyLog[2,1/w]+Log[w]^2/2},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-1/z,0] && Less[Abs[Arg[1-1/z]],Pi] && Less[Abs[Arg[z]],Pi] &&
          Unequal[1-1/w,0] && Less[Abs[Arg[1-1/w]],Pi] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleChartRRMinus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,r=Sqrt[-f/g],d0=f+g*x^2},
    With[{z=(x-q)/(r-q),w=(x-q)/(-r-q),j=q-x,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-1/z]+Log[z],bc=Log[1-1/w]+Log[w],gb=PolyLog[2,1/z]+Log[z]^2/2,gc=PolyLog[2,1/w]+Log[w]^2/2},((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-1/z,0] && Less[Abs[Arg[1-1/z]],Pi] && Less[Abs[Arg[z]],Pi] &&
          Unequal[1-1/w,0] && Less[Abs[Arg[1-1/w]],Pi] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleAtRootChartDPlus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,d0=f+g*x^2},
    With[{z=(x-q)/(-q-q),j=x-q,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-z],gb=-PolyLog[2,z]},((a+b*Log[w0]-b*p*bb)*Log[j]-b*p*Log[j]^2/2+b*p*gb)/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[e*h,0] && EqQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleAtRootChartDMinus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,d0=f+g*x^2},
    With[{z=(x-q)/(-q-q),j=q-x,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-z],gb=-PolyLog[2,z]},((a+b*Log[w0]-b*p*bb)*Log[j]-b*p*Log[j]^2/2+b*p*gb)/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[e*h,0] && EqQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleAtRootChartRPlus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,d0=f+g*x^2},
    With[{z=(x-q)/(-q-q),j=x-q,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-1/z]+Log[z],gb=PolyLog[2,1/z]+Log[z]^2/2},((a+b*Log[w0]-b*p*bb)*Log[j]-b*p*Log[j]^2/2+b*p*gb)/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-1/z,0] && Less[Abs[Arg[1-1/z]],Pi] && Less[Abs[Arg[z]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[e*h,0] && EqQ[f+g*(e/h)^2,0]

(* integration.rubiExtension03_04SimplePoleAtRootChartRMinus *)
Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x_Symbol] :=
  With[{q=-e/h,d0=f+g*x^2},
    With[{z=(x-q)/(-q-q),j=q-x,w0=c*d0^p},
      ConditionalExpression[With[{bb=Log[1-1/z]+Log[z],gb=PolyLog[2,1/z]+Log[z]^2/2},((a+b*Log[w0]-b*p*bb)*Log[j]-b*p*Log[j]^2/2+b*p*gb)/h],
          Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
          Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[j,0] && Less[Abs[Arg[j]],Pi] &&
          Unequal[1-1/z,0] && Less[Abs[Arg[1-1/z]],Pi] && Less[Abs[Arg[z]],Pi]]]] /;
  FreeQ[{a,b,c,f,g,p,e,h},x] && NeQ[e*h,0] && EqQ[f+g*(e/h)^2,0]

(* C: the real-sign chart where the released noncoincident pole rule
   would introduce a negative logarithm argument. *)

(* integration.rubiExtension03_04AffineLogAtZero *)
Int[(a_.+b_.*Log[c_.*(d_+e_.*x_)^p_.])/x_,x_Symbol] :=
  With[{L=a+b*Log[c*(d+e*x)^p],z=-e*x/d},
    (L-b*p*Log[1-z])*Log[x]-b*p*PolyLog[2,z]] /;
  FreeQ[{a,b,c,d,e,p},x] && GtQ[e/d,0]

(* integration.rubiExtension03_04AffineLogAtZeroDirectChart *)
Int[(a_.+b_.*Log[c_.*(d_+e_.*x_)^p_.])/x_,x_Symbol] :=
  With[{d0=d+e*x,z=-e*x/d},
    With[{w0=c*d0^p},
      ConditionalExpression[(a+b*Log[w0]-b*p*Log[1-z])*Log[x]-b*p*PolyLog[2,z],
        Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi]) &&
        Unequal[w0,0] && Less[Abs[Arg[w0]],Pi] && Unequal[x,0] && Less[Abs[Arg[x]],Pi] &&
        Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,p},x] && NeQ[d*e,0]
