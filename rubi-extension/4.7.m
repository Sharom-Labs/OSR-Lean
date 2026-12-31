(* Extends Rubi 4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m
   and 4.7.7 F^(c (a+b x)) trig(d+e x)^n.m.
   Try released constructive rules first, before the inert fallback.
   None of these rules is part of released Rubi. *)

(* integration.rubiExtension04_07AlignedSines *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Sin[c_.+d_.*x_]^n_., x_Symbol] :=
  Cos[a-c]^m*Int[u*Sin[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sin[a-c],0]

(* All partial fractions of two poles at once: r+s integrals with one pole each. The rules without AtOnce
   prove the same from products with numerators, which then need the expansions below. *)
(* integration.rubiExtension04_07SplitSinesAtOnce *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Sin[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m,s=-n,p=Sin[a-c],q=Cot[a-c]},
    Total[Table[(-1/p)^s*Sum[With[{k=r-j-2*l},Binomial[s+k-1,k]*If[EqQ[k,0],1,q^k]*Binomial[IntPart[(s+k+1)/2]+l-1,l]],{l,0,IntPart[(r-j)/2]}]*
      Int[u*If[OddQ[r+s-j],Cos[a+b*x],1]*Sin[a+b*x]^(-j),x],{j,1,r}]] +
    Total[Table[(1/p)^r*Sum[With[{k=s-j-2*l},Binomial[r+k-1,k]*If[EqQ[k,0],1,(-q)^k]*Binomial[IntPart[(r+k+1)/2]+l-1,l]],{l,0,IntPart[(s-j)/2]}]*
      Int[u*If[OddQ[r+s-j],Cos[c+b*x],1]*Sin[c+b*x]^(-j),x],{j,1,s}]]] /;
  FreeQ[{a,b,c,d,m,n},x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitSines *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Sin[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sin[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(Cos[c+b*x]/p)^i*(-Cos[a+b*x]/p)^(w-i)*
      Sin[a+b*x]^(i-r)*Sin[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07AlignedCosines *)
Int[u_.*Cos[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  Cos[a-c]^m*Int[u*Cos[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitCosinesAtOnce *)
Int[u_.*Cos[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m,s=-n,p=Sin[a-c],q=Cot[a-c]},
    Total[Table[(-1/p)^s*Sum[With[{k=r-j-2*l},Binomial[s+k-1,k]*If[EqQ[k,0],1,q^k]*Binomial[IntPart[(s+k+1)/2]+l-1,l]],{l,0,IntPart[(r-j)/2]}]*
      Int[u*If[OddQ[r+s-j],(-Sin[a+b*x]),1]*Cos[a+b*x]^(-j),x],{j,1,r}]] +
    Total[Table[(1/p)^r*Sum[With[{k=s-j-2*l},Binomial[r+k-1,k]*If[EqQ[k,0],1,(-q)^k]*Binomial[IntPart[(r+k+1)/2]+l-1,l]],{l,0,IntPart[(s-j)/2]}]*
      Int[u*If[OddQ[r+s-j],(-Sin[c+b*x]),1]*Cos[c+b*x]^(-j),x],{j,1,s}]]] /;
  FreeQ[{a,b,c,d,m,n},x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitCosines *)
Int[u_.*Cos[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sin[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(-Sin[c+b*x]/p)^i*(Sin[a+b*x]/p)^(w-i)*
      Cos[a+b*x]^(i-r)*Cos[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07AlignedSineCosine *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  Sin[a-c]^m*Int[u*Cos[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Cos[a-c],0]

(* integration.rubiExtension04_07SplitSineCosineAtOnce *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m,s=-n,p=-Cos[a-c],q=-Tan[a-c]},
    Total[Table[(-1/p)^s*Sum[With[{k=r-j-2*l},Binomial[s+k-1,k]*If[EqQ[k,0],1,q^k]*Binomial[IntPart[(s+k+1)/2]+l-1,l]],{l,0,IntPart[(r-j)/2]}]*
      Int[u*If[OddQ[r+s-j],Cos[a+b*x],1]*Sin[a+b*x]^(-j),x],{j,1,r}]] +
    Total[Table[(1/p)^r*Sum[With[{k=s-j-2*l},Binomial[r+k-1,k]*If[EqQ[k,0],1,(-q)^k]*Binomial[IntPart[(r+k+1)/2]+l-1,l]],{l,0,IntPart[(s-j)/2]}]*
      Int[u*If[OddQ[r+s-j],(-Sin[c+b*x]),1]*Cos[c+b*x]^(-j),x],{j,1,s}]]] /;
  FreeQ[{a,b,c,d,m,n},x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cos[a-c],0]

(* integration.rubiExtension04_07SplitSineCosine *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Cos[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(Sin[c+b*x]/p)^i*(Cos[a+b*x]/p)^(w-i)*
      Sin[a+b*x]^(i-r)*Cos[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cos[a-c],0]

(* integration.rubiExtension04_07ExpandSineAtSine *)
Int[u_.*Sin[a_.+b_.*x_]^p_.*Sin[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Sin[c+b*x])^i]*If[EqQ[p-i,0],1,(Sin[a-c]*Cos[c+b*x])^(p-i)]*Sin[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandSineAtCosine *)
Int[u_.*Sin[a_.+b_.*x_]^p_.*Cos[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Sin[c+b*x])^i]*If[EqQ[p-i,0],1,(Sin[a-c]*Cos[c+b*x])^(p-i)]*Cos[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandCosineAtSine *)
Int[u_.*Cos[a_.+b_.*x_]^p_.*Sin[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Cos[c+b*x])^i]*If[EqQ[p-i,0],1,(-Sin[a-c]*Sin[c+b*x])^(p-i)]*Sin[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandCosineAtCosine *)
Int[u_.*Cos[a_.+b_.*x_]^p_.*Cos[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Cos[c+b*x])^i]*If[EqQ[p-i,0],1,(-Sin[a-c]*Sin[c+b*x])^(p-i)]*Cos[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07NormalizeHeads *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sin,m,Cos,0,Tan,m,Cot,-m,Sec,0,Csc,-m],q=Switch[F,Sin,0,Cos,m,Tan,-m,Cot,m,Sec,-m,Csc,0],
    r=Switch[G,Sin,n,Cos,0,Tan,n,Cot,-n,Sec,0,Csc,-n],s=Switch[G,Sin,0,Cos,n,Tan,-n,Cot,n,Sec,-n,Csc,0]},
    Int[u*Sin[a+b*x]^p*Cos[a+b*x]^q*Sin[c+b*x]^r*Cos[c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},F] && MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,b] && NeQ[a,c] &&
  (MemberQ[{Tan,Cot,Sec,Csc},F] || MemberQ[{Tan,Cot,Sec,Csc},G])

(* integration.rubiExtension04_07ReflectAndNormalize *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sin,m,Cos,0,Tan,m,Cot,-m,Sec,0,Csc,-m],q=Switch[F,Sin,0,Cos,m,Tan,-m,Cot,m,Sec,-m,Csc,0],
    r=Switch[G,Sin,n,Cos,0,Tan,n,Cot,-n,Sec,0,Csc,-n],s=Switch[G,Sin,0,Cos,n,Tan,-n,Cot,n,Sec,-n,Csc,0]},
    (-1)^r*Int[u*Sin[a+b*x]^p*Cos[a+b*x]^q*Sin[-c+b*x]^r*Cos[-c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},F] && MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,-b]

(* integration.rubiExtension04_07ExpandDifferentSlopeHarmonics *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{q=Switch[F,Sin,-1,Cos,1],k=Switch[F,Sin,I,Cos,1]},
    u/(2*k)^m*Total[Table[Binomial[m,j]*q^j*E^(I*(m-2*j)*a)*
      Int[E^(I*(m-2*j)*b*x)*G[c+d*x]^n,x],{j,0,m}]]] /;
  FreeQ[{u,a,b,c,d,m,n},x] && MemberQ[{Sin,Cos},F] && MemberQ[{Sec,Csc,Tan,Cot},G] &&
  IGtQ[m,0] && IGtQ[n,0] && NeQ[b,0] && NeQ[d,0] && NeQ[d,b] && NeQ[d,-b]

(* 4.7.7: after the corresponding released #22 or #24 fails its Gauss cut
   check. The local domain depends on x, so it is not an Int selector. *)

(* integration.rubiExtension04_07ReciprocalGaussChart *)
Int[E^(r_.*x_)*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{s=Switch[G,Sec,-1,Csc,1],k=Switch[G,Sec,2,Csc,2*I],p=r-I*n*d},
    With[{q=p/(-2*I*d),z=s*E^(-2*I*(c+d*x))},
      ConditionalExpression[k^n*E^(-I*n*(c+d*x))*E^(r*x)/p*Hypergeometric2F1[n,q,1+q,z],
        Not[Element[q,Integers] && LessEqual[q,0]] && (Unequal[Arg[z],0] || Less[Abs[z],1])]]] /;
  FreeQ[{r,c,d,n},x] && MemberQ[{Sec,Csc},G] && IGtQ[n,0] && NeQ[d,0]
(* Extends 4.7.7 F^(c (a+b x)) trig(d+e x)^n.m. These proposals are not part of released Rubi. *)

(* Exponential times a power of a sum. Place after released rules for this family.
   As elsewhere, a result is used only on its written domain; no branch of a
   power is distributed over a product. The first matching orientation wins. *)


(* Normalize equal orders before using a special function. *)

(* integration.rubiExtension04_07NormalizeEqualSinCsc *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  (f*Sin[d+e*x])^p*(g*Csc[d+e*x])^q*Int[F^ex,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* integration.rubiExtension04_07NormalizeEqualCosSec *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  (f*Cos[d+e*x])^p*(g*Sec[d+e*x])^q*Int[F^ex,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* integration.rubiExtension04_07NormalizeEqualCosTanReflected *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Tan[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Cos[d+e*x])^p*(g*Tan[d+e*x])^q/(Sin[-d-e*x])^p)*Int[F^ex*(Sin[-d-e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && LtQ[f*g,0]

(* integration.rubiExtension04_07NormalizeEqualCosTan *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Tan[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Cos[d+e*x])^p*(g*Tan[d+e*x])^q/(Sin[d+e*x])^p)*Int[F^ex*(Sin[d+e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* integration.rubiExtension04_07NormalizeEqualSinCotReflected *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Cot[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Sin[d+e*x])^p*(g*Cot[d+e*x])^q/(Cos[Pi+d+e*x])^p)*Int[F^ex*(Cos[Pi+d+e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && LtQ[f*g,0]

(* integration.rubiExtension04_07NormalizeEqualSinCot *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Cot[d_.+e_.*x_])^q_, x_Symbol] :=
  ((f*Sin[d+e*x])^p*(g*Cot[d+e*x])^q/(Cos[d+e*x])^p)*Int[F^ex*(Cos[d+e*x])^p,x] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]

(* At normalized rate one the Gauss head is unnecessary. *)

(* integration.rubiExtension04_07TrigSumRateOnePositiveMode *)
Int[F_^ex_*(g_.*Cos[d_.+e_.*x_]+f_.*Sin[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{q=-((g+I*f)/(g-I*f))*Exp[-2*(I*(d+e*x))]},
    -(F^ex*(g*Cos[d+e*x]+f*Sin[d+e*x])^n/(q*(1-q)^n))*
      (1-q)^(n+1)/((-2*I*e)*(n+1))] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && NeQ[n,-1] && Not[IGtQ[n,0]] &&
    NeQ[g-I*f,0] && NeQ[g+I*f,0] && EqQ[Coeff[ex,x,1]*Log[F]+((n+2)*I*e),0]

(* integration.rubiExtension04_07TrigSumRateOneNegativeMode *)
Int[F_^ex_*(g_.*Cos[d_.+e_.*x_]+f_.*Sin[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{q=-((g-I*f)/(g+I*f))*Exp[-2*(-I*(d+e*x))]},
    -(F^ex*(g*Cos[d+e*x]+f*Sin[d+e*x])^n/(q*(1-q)^n))*
      (1-q)^(n+1)/((2*I*e)*(n+1))] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && NeQ[n,-1] && Not[IGtQ[n,0]] &&
    NeQ[g+I*f,0] && NeQ[g-I*f,0] && EqQ[Coeff[ex,x,1]*Log[F]+(-(n+2)*I*e),0]

(* integration.rubiExtension04_07TrigSumPositiveMode *)
Int[F_^ex_*(g_.*Cos[d_.+e_.*x_]+f_.*Sin[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{u=I*(d+e*x), q=-((g+I*f)/(g-I*f))*Exp[-2*(I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+n*(I*e))/(-2*(I*e))},
    ((g*Cos[d+e*x]+f*Sin[d+e*x])^n/(Exp[n*u]*(1-q)^n))*
      (F^ex*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,q]/(-2*I*e*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && Not[IGtQ[n,0]] && NeQ[g-I*f,0] && NeQ[g+I*f,0]

(* integration.rubiExtension04_07TrigSumNegativeMode *)
Int[F_^ex_*(g_.*Cos[d_.+e_.*x_]+f_.*Sin[d_.+e_.*x_])^n_, x_Symbol] :=
  With[{u=-I*(d+e*x), q=-((g-I*f)/(g+I*f))*Exp[-2*(-I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+n*(-I*e))/(-2*(-I*e))},
    ((g*Cos[d+e*x]+f*Sin[d+e*x])^n/(Exp[n*u]*(1-q)^n))*
      (F^ex*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,q]/(-2*(-I*e)*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0] && Not[IGtQ[n,0]] && NeQ[g-I*f,0] && NeQ[g+I*f,0]

(* Normalize the remaining source heads to one sine and one cosine.
   An order that simplifies to zero drops out before the residual is evaluated. *)

(* integration.rubiExtension04_07NormalizeSinTan *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Tan[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p+q)*Cos[d+e*x]^(-q)}, ((f*Sin[d+e*x])^p*(g*Tan[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeSinCot *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Cot[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p-q)*Cos[d+e*x]^(q)}, ((f*Sin[d+e*x])^p*(g*Cot[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q]

(* integration.rubiExtension04_07NormalizeSinSec *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p)*Cos[d+e*x]^(-q)}, ((f*Sin[d+e*x])^p*(g*Sec[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeSinCscToReciprocal *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Csc[d+e*x]^(q-p), rate=Coeff[ex,x,1]*Log[F]},
    (F^ex*(f*Sin[d+e*x])^p*(g*Csc[d+e*x])^q/(Exp[rate*x]*normalized))*
      Int[Exp[rate*x]*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && IGtQ[q-p,0]

(* integration.rubiExtension04_07NormalizeSinCsc *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p-q)*Cos[d+e*x]^(0)}, ((f*Sin[d+e*x])^p*(g*Csc[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q]

(* integration.rubiExtension04_07NormalizeCosTan *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Tan[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(q)*Cos[d+e*x]^(p-q)}, ((f*Cos[d+e*x])^p*(g*Tan[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q]

(* integration.rubiExtension04_07NormalizeCosCot *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Cot[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-q)*Cos[d+e*x]^(p+q)}, ((f*Cos[d+e*x])^p*(g*Cot[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeCosSecToReciprocal *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sec[d+e*x]^(q-p), rate=Coeff[ex,x,1]*Log[F]},
    (F^ex*(f*Cos[d+e*x])^p*(g*Sec[d+e*x])^q/(Exp[rate*x]*normalized))*
      Int[Exp[rate*x]*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && IGtQ[q-p,0]

(* integration.rubiExtension04_07NormalizeCosSec *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(0)*Cos[d+e*x]^(p-q)}, ((f*Cos[d+e*x])^p*(g*Sec[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x] && NeQ[p,q]

(* integration.rubiExtension04_07NormalizeCosCsc *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-q)*Cos[d+e*x]^(p)}, ((f*Cos[d+e*x])^p*(g*Csc[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeTanTan *)
Int[F_^ex_*(f_.*Tan[d_.+e_.*x_])^p_*(g_.*Tan[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p+q)*Cos[d+e*x]^(-p-q)}, ((f*Tan[d+e*x])^p*(g*Tan[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeTanCot *)
Int[F_^ex_*(f_.*Tan[d_.+e_.*x_])^p_*(g_.*Cot[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p-q)*Cos[d+e*x]^(-p+q)}, ((f*Tan[d+e*x])^p*(g*Cot[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeTanSec *)
Int[F_^ex_*(f_.*Tan[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p)*Cos[d+e*x]^(-p-q)}, ((f*Tan[d+e*x])^p*(g*Sec[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeTanCsc *)
Int[F_^ex_*(f_.*Tan[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p-q)*Cos[d+e*x]^(-p)}, ((f*Tan[d+e*x])^p*(g*Csc[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeCotCot *)
Int[F_^ex_*(f_.*Cot[d_.+e_.*x_])^p_*(g_.*Cot[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-p-q)*Cos[d+e*x]^(p+q)}, ((f*Cot[d+e*x])^p*(g*Cot[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeCotSec *)
Int[F_^ex_*(f_.*Cot[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-p)*Cos[d+e*x]^(p-q)}, ((f*Cot[d+e*x])^p*(g*Sec[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeCotCsc *)
Int[F_^ex_*(f_.*Cot[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-p-q)*Cos[d+e*x]^(p)}, ((f*Cot[d+e*x])^p*(g*Csc[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeSecSec *)
Int[F_^ex_*(f_.*Sec[d_.+e_.*x_])^p_*(g_.*Sec[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(0)*Cos[d+e*x]^(-p-q)}, ((f*Sec[d+e*x])^p*(g*Sec[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeSecCsc *)
Int[F_^ex_*(f_.*Sec[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-q)*Cos[d+e*x]^(-p)}, ((f*Sec[d+e*x])^p*(g*Csc[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeCscCsc *)
Int[F_^ex_*(f_.*Csc[d_.+e_.*x_])^p_*(g_.*Csc[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-p-q)*Cos[d+e*x]^(0)}, ((f*Csc[d+e*x])^p*(g*Csc[d+e*x])^q/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p,g,q},x]

(* integration.rubiExtension04_07NormalizeTan *)
Int[F_^ex_*(f_.*Tan[d_.+e_.*x_])^p_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(p)*Cos[d+e*x]^(-p)}, ((f*Tan[d+e*x])^p/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x]

(* integration.rubiExtension04_07NormalizeCot *)
Int[F_^ex_*(f_.*Cot[d_.+e_.*x_])^p_, x_Symbol] :=
  With[{normalized=Sin[d+e*x]^(-p)*Cos[d+e*x]^(p)}, ((f*Cot[d+e*x])^p/normalized)*Int[F^ex*normalized,x]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x]

(* The double-angle coordinate leaves one binomial at equal orders. *)

(* integration.rubiExtension04_07TrigEqualAnglePositiveMode *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Cos[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{u=2*I*(d+e*x), z=Exp[-2*(2*I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+p*(2*I*e))/(-2*(2*I*e))},
    ((f*Sin[d+e*x])^p*(g*Cos[d+e*x])^q/(Exp[p*u]*(1-z)^p))*
      (F^ex*Exp[p*u]*Hypergeometric2F1[-p,beta,beta+1,z]/((-2*(2*I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && NeQ[F,0] && NeQ[e,0]

(* integration.rubiExtension04_07TrigEqualAngleNegativeMode *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*(g_.*Cos[d_.+e_.*x_])^q_, x_Symbol] :=
  With[{u=-2*I*(d+e*x), z=Exp[-2*(-2*I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+p*(-2*I*e))/(-2*(-2*I*e))},
    ((f*Sin[d+e*x])^p*(g*Cos[d+e*x])^q/(Exp[p*u]*(1-z)^p))*
      (F^ex*Exp[p*u]*Hypergeometric2F1[-p,beta,beta+1,z]/((-2*(-2*I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q] && NeQ[F,0] && NeQ[e,0]

(* A linear angle factor expands to two single-power residuals. *)

(* integration.rubiExtension04_07NormalizeLinearSin *)
Int[F_^ex_*(f_.*Cos[d_.+e_.*x_])^p_*g_.*Sin[d_.+e_.*x_], x_Symbol] :=
  g/(2*I)*(Int[Exp[ex*Log[F]+I*(d+e*x)]*(f*Cos[d+e*x])^p,x] - Int[Exp[ex*Log[F]-I*(d+e*x)]*(f*Cos[d+e*x])^p,x]) /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p},x] && NeQ[F,0]

(* integration.rubiExtension04_07NormalizeLinearCos *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_*g_.*Cos[d_.+e_.*x_], x_Symbol] :=
  g/2*(Int[Exp[ex*Log[F]+I*(d+e*x)]*(f*Sin[d+e*x])^p,x]  +  Int[Exp[ex*Log[F]-I*(d+e*x)]*(f*Sin[d+e*x])^p,x]) /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p},x] && NeQ[F,0]

(* Two distinct, nonzero orders after the one-binomial rules.
   The coordinate is chosen by parameters; the written result has its own domain. *)

(* integration.rubiExtension04_07TrigAppellPositiveMode *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_.*(g_.*Cos[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=I*(d+e*x), z=Exp[-2*(I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+q)*(I*e))/(-2*(I*e))},
    ((f*Sin[d+e*x])^p*(g*Cos[d+e*x])^q/(Exp[(p+q)*u]*(1-z)^p*(1+z)^q))*
      (F^ex*Exp[(p+q)*u]*AppellF1[beta,-p,-q,beta+1,z,-z]/((-2*(I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*q*(p-q),0]

(* integration.rubiExtension04_07TrigAppellNegativeMode *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_.*(g_.*Cos[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=-I*(d+e*x), z=Exp[-2*(-I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+q)*(-I*e))/(-2*(-I*e))},
    ((f*Sin[d+e*x])^p*(g*Cos[d+e*x])^q/(Exp[(p+q)*u]*(1-z)^p*(1+z)^q))*
      (F^ex*Exp[(p+q)*u]*AppellF1[beta,-p,-q,beta+1,z,-z]/((-2*(-I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*q*(p-q),0]

(* Reciprocal heads that represent a written order of -1. *)

(* integration.rubiExtension04_07TrigAppellCscPositiveMode *)
Int[F_^ex_*Csc[d_.+e_.*x_]*(g_.*Cos[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=I*(d+e*x), z=Exp[-2*(I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+((-1)+q)*(I*e))/(-2*(I*e))},
    (Csc[d+e*x]*(g*Cos[d+e*x])^q/(Exp[((-1)+q)*u]*(1-z)^(-1)*(1+z)^q))*
      (F^ex*Exp[((-1)+q)*u]*AppellF1[beta,-(-1),-q,beta+1,z,-z]/((-2*(I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,g,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[(-1)*q*((-1)-q),0]

(* integration.rubiExtension04_07TrigAppellCscNegativeMode *)
Int[F_^ex_*Csc[d_.+e_.*x_]*(g_.*Cos[d_.+e_.*x_])^q_., x_Symbol] :=
  With[{u=-I*(d+e*x), z=Exp[-2*(-I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+((-1)+q)*(-I*e))/(-2*(-I*e))},
    (Csc[d+e*x]*(g*Cos[d+e*x])^q/(Exp[((-1)+q)*u]*(1-z)^(-1)*(1+z)^q))*
      (F^ex*Exp[((-1)+q)*u]*AppellF1[beta,-(-1),-q,beta+1,z,-z]/((-2*(-I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,g,q},x] && NeQ[F,0] && NeQ[e,0] && NeQ[(-1)*q*((-1)-q),0]


(* integration.rubiExtension04_07TrigAppellSecPositiveMode *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_.*Sec[d_.+e_.*x_], x_Symbol] :=
  With[{u=I*(d+e*x), z=Exp[-2*(I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+(-1))*(I*e))/(-2*(I*e))},
    ((f*Sin[d+e*x])^p*Sec[d+e*x]/(Exp[(p+(-1))*u]*(1-z)^p*(1+z)^(-1)))*
      (F^ex*Exp[(p+(-1))*u]*AppellF1[beta,-p,-(-1),beta+1,z,-z]/((-2*(I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*(-1)*(p-(-1)),0]

(* integration.rubiExtension04_07TrigAppellSecNegativeMode *)
Int[F_^ex_*(f_.*Sin[d_.+e_.*x_])^p_.*Sec[d_.+e_.*x_], x_Symbol] :=
  With[{u=-I*(d+e*x), z=Exp[-2*(-I*(d+e*x))], beta=(Coeff[ex,x,1]*Log[F]+(p+(-1))*(-I*e))/(-2*(-I*e))},
    ((f*Sin[d+e*x])^p*Sec[d+e*x]/(Exp[(p+(-1))*u]*(1-z)^p*(1+z)^(-1)))*
      (F^ex*Exp[(p+(-1))*u]*AppellF1[beta,-p,-(-1),beta+1,z,-z]/((-2*(-I*e))*beta)) /;
    Not[ILtQ[beta,1]]] /;
  LinearQ[ex,x] && FreeQ[{F,d,e,f,p},x] && NeQ[F,0] && NeQ[e,0] && NeQ[p*(-1)*(p-(-1)),0]
