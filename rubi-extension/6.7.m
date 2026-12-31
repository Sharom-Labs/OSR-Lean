(* Extends Rubi 6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m.
   Try released constructive rules first, before the inert fallback.
   None of these rules is part of released Rubi. *)

(* integration.rubiExtension06_07AlignedSinesHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_.*Sinh[c_.+d_.*x_]^n_., x_Symbol] :=
  Cosh[a-c]^m*Int[u*Sinh[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitSinesHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_.*Sinh[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sinh[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(Cosh[c+b*x]/p)^i*(-Cosh[a+b*x]/p)^(w-i)*
      Sinh[a+b*x]^(i-r)*Sinh[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sinh[a-c],0]

(* integration.rubiExtension06_07AlignedCosinesHyperbolic *)
Int[u_.*Cosh[a_.+b_.*x_]^m_.*Cosh[c_.+d_.*x_]^n_., x_Symbol] :=
  Cosh[a-c]^m*Int[u*Cosh[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitCosinesHyperbolic *)
Int[u_.*Cosh[a_.+b_.*x_]^m_.*Cosh[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sinh[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(-Sinh[c+b*x]/p)^i*(Sinh[a+b*x]/p)^(w-i)*
      Cosh[a+b*x]^(i-r)*Cosh[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitSineCosineHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_.*Cosh[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Cosh[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(-Sinh[c+b*x]/p)^i*(Cosh[a+b*x]/p)^(w-i)*
      Sinh[a+b*x]^(i-r)*Cosh[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cosh[a-c],0]

(* integration.rubiExtension06_07ExpandSineAtSine *)
Int[u_.*Sinh[a_.+b_.*x_]^p_.*Sinh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Sinh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Cosh[c+b*x])^(p-i)]*Sinh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandSineAtCosine *)
Int[u_.*Sinh[a_.+b_.*x_]^p_.*Cosh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Sinh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Cosh[c+b*x])^(p-i)]*Cosh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandCosineAtSine *)
Int[u_.*Cosh[a_.+b_.*x_]^p_.*Sinh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Cosh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Sinh[c+b*x])^(p-i)]*Sinh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandCosineAtCosine *)
Int[u_.*Cosh[a_.+b_.*x_]^p_.*Cosh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Cosh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Sinh[c+b*x])^(p-i)]*Cosh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07NormalizeHeads *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sinh,m,Cosh,0,Tanh,m,Coth,-m,Sech,0,Csch,-m],q=Switch[F,Sinh,0,Cosh,m,Tanh,-m,Coth,m,Sech,-m,Csch,0],
    r=Switch[G,Sinh,n,Cosh,0,Tanh,n,Coth,-n,Sech,0,Csch,-n],s=Switch[G,Sinh,0,Cosh,n,Tanh,-n,Coth,n,Sech,-n,Csch,0]},
    Int[u*Sinh[a+b*x]^p*Cosh[a+b*x]^q*Sinh[c+b*x]^r*Cosh[c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},F] && MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,b] && NeQ[a,c] &&
  (MemberQ[{Tanh,Coth,Sech,Csch},F] || MemberQ[{Tanh,Coth,Sech,Csch},G])

(* integration.rubiExtension06_07ReflectAndNormalize *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sinh,m,Cosh,0,Tanh,m,Coth,-m,Sech,0,Csch,-m],q=Switch[F,Sinh,0,Cosh,m,Tanh,-m,Coth,m,Sech,-m,Csch,0],
    r=Switch[G,Sinh,n,Cosh,0,Tanh,n,Coth,-n,Sech,0,Csch,-n],s=Switch[G,Sinh,0,Cosh,n,Tanh,-n,Coth,n,Sech,-n,Csch,0]},
    (-1)^r*Int[u*Sinh[a+b*x]^p*Cosh[a+b*x]^q*Sinh[-c+b*x]^r*Cosh[-c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},F] && MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,-b]
(* Extends 6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m. These proposals are not part of released Rubi. *)

(* Exponential times a power of a sum. Place after released rules for this family.
   As elsewhere, a result is used only on its written domain; no branch of a
   power is distributed over a product. The first matching orientation wins. *)


(* Normalize equal orders before using a special function. *)

(* integration.rubiExtension06_07NormalizeEqualSinhCsch *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  (f*Sinh[d+e*x])^p*(g*Csch[d+e*x])^q*Int[F^ex,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* integration.rubiExtension06_07NormalizeEqualCoshSech *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  (f*Cosh[d+e*x])^p*(g*Sech[d+e*x])^q*Int[F^ex,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* integration.rubiExtension06_07NormalizeEqualCoshTanhReflected *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Cosh[d+e*x])^p*(g*Tanh[d+e*x])^q/(Sinh[-d-e*x])^p)*Int[F^ex*(Sinh[-d-e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && LtQ[f*g,0]

(* integration.rubiExtension06_07NormalizeEqualCoshTanh *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Cosh[d+e*x])^p*(g*Tanh[d+e*x])^q/(Sinh[d+e*x])^p)*Int[F^ex*(Sinh[d+e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* integration.rubiExtension06_07NormalizeEqualSinhCothReflected *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Sinh[d+e*x])^p*(g*Coth[d+e*x])^q/(-Cosh[d+e*x])^p)*Int[F^ex*(-Cosh[d+e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && LtQ[f*g,0]

(* integration.rubiExtension06_07NormalizeEqualSinhCoth *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Sinh[d+e*x])^p*(g*Coth[d+e*x])^q/(Cosh[d+e*x])^p)*Int[F^ex*(Cosh[d+e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* At normalized rate one the Gauss head is unnecessary. *)

(* integration.rubiExtension06_07HyperbolicSumRateOnePositiveMode *)
Int[F_^ex_*(g_.*Cosh[d_.+e_.*x_]+f_.*Sinh[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{q=-((g-f)/(g+f))*Exp[-2*((d+e*x))]},
    -(F^ex*(g*Cosh[d+e*x]+f*Sinh[d+e*x])^n/(q*(1-q)^n))*
      (1-q)^(n+1)/((-2*e)*(n+1))] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && NeQ[n,-1] && Not[IGtQ[n,0]] &&
    NeQ[g+f,0] && NeQ[g-f,0] && EqQ[Coeff[ex,x,1]*Log[F]+((n+2)*e),0]

(* integration.rubiExtension06_07HyperbolicSumRateOneNegativeMode *)
Int[F_^ex_*(g_.*Cosh[d_.+e_.*x_]+f_.*Sinh[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{q=-((g+f)/(g-f))*Exp[-2*(-(d+e*x))]},
    -(F^ex*(g*Cosh[d+e*x]+f*Sinh[d+e*x])^n/(q*(1-q)^n))*
      (1-q)^(n+1)/((2*e)*(n+1))] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && NeQ[n,-1] && Not[IGtQ[n,0]] &&
    NeQ[g-f,0] && NeQ[g+f,0] && EqQ[Coeff[ex,x,1]*Log[F]+(-(n+2)*e),0]

(* integration.rubiExtension06_07HyperbolicSumPositiveMode *)
Int[F_^ex_*(g_.*Cosh[d_.+e_.*x_]+f_.*Sinh[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{u=(d+e*x), q=-((g-f)/(g+f))*Exp[-2*((d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+n*(e))/(-2*(e))},
    ((g*Cosh[d+e*x]+f*Sinh[d+e*x])^n/(Exp[n*u]*(1-q)^n))*
      (F^ex*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,q]/(-2*(e)*beta)) /;
    Not[ILtQ[beta,1]] &&
      Not[GtQ[(g-f),0] && LtQ[(g+f),0] && Not[ILtQ[(Coeff[ex,x,1]*Log[F]+n*(-e))/(-2*(-e)),1]]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && Not[IGtQ[n,0]] && NeQ[g+f,0] && NeQ[g-f,0]

(* integration.rubiExtension06_07HyperbolicSumNegativeMode *)
Int[F_^ex_*(g_.*Cosh[d_.+e_.*x_]+f_.*Sinh[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{u=-(d+e*x), q=-((g+f)/(g-f))*Exp[-2*(-(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+n*(-e))/(-2*(-e))},
    ((g*Cosh[d+e*x]+f*Sinh[d+e*x])^n/(Exp[n*u]*(1-q)^n))*
      (F^ex*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,q]/(-2*(-e)*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && Not[IGtQ[n,0]] && NeQ[g+f,0] && NeQ[g-f,0]

(* Normalize the remaining source heads to one sine and one cosine.
   An order that simplifies to zero drops out before the residual is evaluated. *)

(* integration.rubiExtension06_07NormalizeSinhTanhReflected *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p+q)*Cosh[d+e*x]^(-q)}, ((f*Sinh[d+e*x])^p*(g*Tanh[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeSinhTanh *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p+q)*Cosh[d+e*x]^(-q)}, ((f*Sinh[d+e*x])^p*(g*Tanh[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeSinhCothReflected *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p-q)*Cosh[d+e*x]^(q)}, ((f*Sinh[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeSinhCoth *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p-q)*Cosh[d+e*x]^(q)}, ((f*Sinh[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeSinhSechReflected *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p)*Cosh[d+e*x]^(-q)}, ((f*Sinh[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeSinhSech *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p)*Cosh[d+e*x]^(-q)}, ((f*Sinh[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeSinhCschReflected *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p-q)*Cosh[d+e*x]^(0)}, ((f*Sinh[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeSinhCsch *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p-q)*Cosh[d+e*x]^(0)}, ((f*Sinh[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeCoshTanhReflected *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(q)*Cosh[d+e*x]^(p-q)}, ((f*Cosh[d+e*x])^p*(g*Tanh[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q] && LtQ[g,0]

(* integration.rubiExtension06_07NormalizeCoshTanh *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(q)*Cosh[d+e*x]^(p-q)}, ((f*Cosh[d+e*x])^p*(g*Tanh[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q] && Not[LtQ[g,0]]

(* integration.rubiExtension06_07NormalizeCoshCothReflected *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-q)*Cosh[d+e*x]^(p+q)}, ((f*Cosh[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[g,0]

(* integration.rubiExtension06_07NormalizeCoshCoth *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-q)*Cosh[d+e*x]^(p+q)}, ((f*Cosh[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[g,0]]

(* integration.rubiExtension06_07NormalizeCoshSech *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(0)*Cosh[d+e*x]^(p-q)}, ((f*Cosh[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q]

(* integration.rubiExtension06_07NormalizeCoshCschReflected *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-q)*Cosh[d+e*x]^(p)}, ((f*Cosh[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[g,0]

(* integration.rubiExtension06_07NormalizeCoshCsch *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-q)*Cosh[d+e*x]^(p)}, ((f*Cosh[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[g,0]]

(* integration.rubiExtension06_07NormalizeTanhTanhReflected *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p+q)*Cosh[d+e*x]^(-p-q)}, ((f*Tanh[d+e*x])^p*(g*Tanh[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeTanhTanh *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Tanh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p+q)*Cosh[d+e*x]^(-p-q)}, ((f*Tanh[d+e*x])^p*(g*Tanh[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeTanhCothReflected *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p-q)*Cosh[d+e*x]^(-p+q)}, ((f*Tanh[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeTanhCoth *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p-q)*Cosh[d+e*x]^(-p+q)}, ((f*Tanh[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeTanhSechReflected *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p)*Cosh[d+e*x]^(-p-q)}, ((f*Tanh[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeTanhSech *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p)*Cosh[d+e*x]^(-p-q)}, ((f*Tanh[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeTanhCschReflected *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p-q)*Cosh[d+e*x]^(-p)}, ((f*Tanh[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeTanhCsch *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p-q)*Cosh[d+e*x]^(-p)}, ((f*Tanh[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeCothCothReflected *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-p-q)*Cosh[d+e*x]^(p+q)}, ((f*Coth[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeCothCoth *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_*(g_.*Coth[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-p-q)*Cosh[d+e*x]^(p+q)}, ((f*Coth[d+e*x])^p*(g*Coth[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeCothSechReflected *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-p)*Cosh[d+e*x]^(p-q)}, ((f*Coth[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeCothSech *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-p)*Cosh[d+e*x]^(p-q)}, ((f*Coth[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeCothCschReflected *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-p-q)*Cosh[d+e*x]^(p)}, ((f*Coth[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeCothCsch *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-p-q)*Cosh[d+e*x]^(p)}, ((f*Coth[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeSechSech *)
Int[F_^ex_*(f_.*Sech[d_.+e_.*x_])^p_*(g_.*Sech[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(0)*Cosh[d+e*x]^(-p-q)}, ((f*Sech[d+e*x])^p*(g*Sech[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension06_07NormalizeSechCschReflected *)
Int[F_^ex_*(f_.*Sech[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-q)*Cosh[d+e*x]^(-p)}, ((f*Sech[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[g,0]

(* integration.rubiExtension06_07NormalizeSechCsch *)
Int[F_^ex_*(f_.*Sech[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-q)*Cosh[d+e*x]^(-p)}, ((f*Sech[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[g,0]]

(* integration.rubiExtension06_07NormalizeCschCschReflected *)
Int[F_^ex_*(f_.*Csch[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-p-q)*Cosh[d+e*x]^(0)}, ((f*Csch[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeCschCsch *)
Int[F_^ex_*(f_.*Csch[d_.+e_.*x_])^p_*(g_.*Csch[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-p-q)*Cosh[d+e*x]^(0)}, ((f*Csch[d+e*x])^p*(g*Csch[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeTanhReflected *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(p)*Cosh[d+e*x]^(-p)}, ((f*Tanh[d+e*x])^p/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeTanh *)
Int[F_^ex_*(f_.*Tanh[d_.+e_.*x_])^p_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(p)*Cosh[d+e*x]^(-p)}, ((f*Tanh[d+e*x])^p/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && Not[LtQ[f,0]]

(* integration.rubiExtension06_07NormalizeCothReflected *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_, x_Symbol] :=
  With[{normalized=(-Sinh[d+e*x])^(-p)*Cosh[d+e*x]^(p)}, ((f*Coth[d+e*x])^p/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && LtQ[f,0]

(* integration.rubiExtension06_07NormalizeCoth *)
Int[F_^ex_*(f_.*Coth[d_.+e_.*x_])^p_, x_Symbol] :=
  With[{normalized=Sinh[d+e*x]^(-p)*Cosh[d+e*x]^(p)}, ((f*Coth[d+e*x])^p/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && Not[LtQ[f,0]]

(* The double-angle coordinate leaves one binomial at equal orders. *)

(* integration.rubiExtension06_07HyperbolicEqualAnglePositiveMode *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Cosh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{u=2*(d+e*x), z=Exp[-2*(2*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+p*(2*e))/(-2*(2*e))},
    ((f*Sinh[d+e*x])^p*(g*Cosh[d+e*x])^q/(Exp[p*u]*(1-z)^p))*
      (F^ex*Exp[p*u]*Hypergeometric2F1[-p,beta,beta+1,z]/((-2*(2*e))*beta)) /;
    Not[ILtQ[beta,1]] && Not[LtQ[f*g,0] && Not[ILtQ[(Coeff[ex,x,1]*Log[F]-2*p*e)/(4*e),1]]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && NeQ[F,0] && NeQ[e,0]

(* integration.rubiExtension06_07HyperbolicEqualAngleNegativeMode *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*(g_.*Cosh[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{u=-2*(d+e*x), z=Exp[-2*(-2*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+p*(-2*e))/(-2*(-2*e))},
    ((f*Sinh[d+e*x])^p*(g*Cosh[d+e*x])^q/(Exp[p*u]*(1-z)^p))*
      (F^ex*Exp[p*u]*Hypergeometric2F1[-p,beta,beta+1,z]/((-2*(-2*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && NeQ[F,0] && NeQ[e,0]

(* A linear angle factor expands to two single-power residuals. *)

(* integration.rubiExtension06_07NormalizeLinearSinh *)
Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*g_.*Sinh[d_.+e_.*x_], x_Symbol] :=
  g/2*(Int[Exp[ex*Log[F]+(d+e*x)]*(f*Cosh[d+e*x])^p,x] - Int[Exp[ex*Log[F]-(d+e*x)]*(f*Cosh[d+e*x])^p,x]) /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p},x] && NeQ[F,0]

(* integration.rubiExtension06_07NormalizeLinearCosh *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_*g_.*Cosh[d_.+e_.*x_], x_Symbol] :=
  g/2*(Int[Exp[ex*Log[F]+(d+e*x)]*(f*Sinh[d+e*x])^p,x]  +  Int[Exp[ex*Log[F]-(d+e*x)]*(f*Sinh[d+e*x])^p,x]) /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p},x] && NeQ[F,0]

(* Two distinct, nonzero orders after the one-binomial rules.
   The coordinate is chosen by parameters; the written result has its own domain. *)

(* integration.rubiExtension06_07HyperbolicAppellPositiveMode *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_.*(g_.*Cosh[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=(d+e*x), z=Exp[-2*((d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+q)*(e))/(-2*(e))},
    ((f*Sinh[d+e*x])^p*(g*Cosh[d+e*x])^q/(Exp[(p+q)*u]*(1-z)^p*(1+z)^q))*
      (F^ex*Exp[(p+q)*u]*AppellF1[beta,-p,-q,beta+1,z,-z]/((-2*(e))*beta)) /;
    Not[ILtQ[beta,1]] && Not[LtQ[f,0] && Not[ILtQ[(Coeff[ex,x,1]*Log[F]-(p+q)*e)/(2*e),1]]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*q*(p-q),0]

(* integration.rubiExtension06_07HyperbolicAppellNegativeMode *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_.*(g_.*Cosh[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=-(d+e*x), z=Exp[-2*(-(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+q)*(-e))/(-2*(-e))},
    ((f*Sinh[d+e*x])^p*(g*Cosh[d+e*x])^q/(Exp[(p+q)*u]*(1-z)^p*(1+z)^q))*
      (F^ex*Exp[(p+q)*u]*AppellF1[beta,-p,-q,beta+1,z,-z]/((-2*(-e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*q*(p-q),0]

(* Reciprocal heads that represent a written order of -1. *)

(* integration.rubiExtension06_07HyperbolicAppellCschPositiveMode *)
Int[F_^ex_*Csch[d_.+e_.*x_]*(g_.*Cosh[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=(d+e*x), z=Exp[-2*((d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+((-1)+q)*(e))/(-2*(e))},
    (Csch[d+e*x]*(g*Cosh[d+e*x])^q/(Exp[((-1)+q)*u]*(1-z)^(-1)*(1+z)^q))*
      (F^ex*Exp[((-1)+q)*u]*AppellF1[beta,-(-1),-q,beta+1,z,-z]/((-2*(e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,g,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[(-1)*q*((-1)-q),0]

(* integration.rubiExtension06_07HyperbolicAppellCschNegativeMode *)
Int[F_^ex_*Csch[d_.+e_.*x_]*(g_.*Cosh[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=-(d+e*x), z=Exp[-2*(-(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+((-1)+q)*(-e))/(-2*(-e))},
    (Csch[d+e*x]*(g*Cosh[d+e*x])^q/(Exp[((-1)+q)*u]*(1-z)^(-1)*(1+z)^q))*
      (F^ex*Exp[((-1)+q)*u]*AppellF1[beta,-(-1),-q,beta+1,z,-z]/((-2*(-e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,g,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[(-1)*q*((-1)-q),0]


(* integration.rubiExtension06_07HyperbolicAppellSechPositiveMode *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_.*Sech[d_.+e_.*x_], x_Symbol] :=
  With[{u=(d+e*x), z=Exp[-2*((d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+(-1))*(e))/(-2*(e))},
    ((f*Sinh[d+e*x])^p*Sech[d+e*x]/(Exp[(p+(-1))*u]*(1-z)^p*(1+z)^(-1)))*
      (F^ex*Exp[(p+(-1))*u]*AppellF1[beta,-p,-(-1),beta+1,z,-z]/((-2*(e))*beta)) /;
    Not[ILtQ[beta,1]] && Not[LtQ[f,0] && Not[ILtQ[(Coeff[ex,x,1]*Log[F]-(p+(-1))*e)/(2*e),1]]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*(-1)*(p-(-1)),0]

(* integration.rubiExtension06_07HyperbolicAppellSechNegativeMode *)
Int[F_^ex_*(f_.*Sinh[d_.+e_.*x_])^p_.*Sech[d_.+e_.*x_], x_Symbol] :=
  With[{u=-(d+e*x), z=Exp[-2*(-(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+(-1))*(-e))/(-2*(-e))},
    ((f*Sinh[d+e*x])^p*Sech[d+e*x]/(Exp[(p+(-1))*u]*(1-z)^p*(1+z)^(-1)))*
      (F^ex*Exp[(p+(-1))*u]*AppellF1[beta,-p,-(-1),beta+1,z,-z]/((-2*(-e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*(-1)*(p-(-1)),0]
