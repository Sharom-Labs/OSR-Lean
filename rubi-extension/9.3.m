(* Extends 9 Miscellaneous/9.3 Miscellaneous integration rules.m.
   These rules are not part of released Rubi. The insertion anchor is
   immediately before the final CannotIntegrate rule, after productive
   released substitutions and their lower-dimensional terminals. *)

(* integration.rubiExtension09_03ComposedDirectPole *)
Int[x_^p_*(x_+g_)^j_,x_Symbol] :=
  With[{h=-g,l=-j},
    With[{z=x/h,a=p+1},
    ConditionalExpression[(-h)^(-l)*(x^a/a)*Hypergeometric2F1[l,a,a+1,z],
      Unequal[x,0] && Less[Abs[Arg[x]],Pi] && Unequal[x-h,0] &&
      Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]] /;
  FreeQ[{g,j,p},x] && NeQ[g,0] && ILtQ[j,0] && Not[IntegerQ[p]]

(* integration.rubiExtension09_03ComposedReciprocalPole *)
Int[x_^p_*(x_+g_)^j_,x_Symbol] :=
  With[{h=-g,l=-j},
    With[{z=h/x,v=1/x,a=l-p-1},
    ConditionalExpression[-(v^a/a)*Hypergeometric2F1[l,a,a+1,z],
      Unequal[x,0] && Less[Abs[Arg[x]],Pi] && Unequal[x-h,0] &&
      Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi]]]] /;
  FreeQ[{g,j,p},x] && NeQ[g,0] && ILtQ[j,0] && Not[IntegerQ[p]]

(* integration.rubiExtension09_03ComposedInnerPower *)
Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x_Symbol] :=
  With[{k=(m+1)/n,j=1/q,xx=x^n},
    With[{w=c+d*xx},
      With[{u=w^q},
        ConditionalExpression[(e*x)^m*x/xx^k*j/(n*d^k)*
          Subst[Int[x^(j-1)*(x^j-c)^(k-1)*(a+b*x)^p,x],x,u],
          Unequal[x,0] && (Element[n,Integers] || Less[Abs[Arg[x]],Pi]) &&
          Unequal[e*x,0] && (Element[m,Integers] || Less[Abs[Arg[e*x]],Pi]) &&
          Unequal[w,0] && (Element[q,Integers] || Less[Abs[Arg[w]],Pi]) &&
          Unequal[a+b*u,0] && (Element[p,Integers] || Less[Abs[Arg[a+b*u]],Pi]) &&
          (GreaterEqual[k,1] || Unequal[u^j,c])]]]] /;
  FreeQ[{a,b,c,d,e,m,n,p,q},x] && NeQ[d*n*q,0] && IntegerQ[(m+1)/n] && (NeQ[c,0] || NeQ[d,1] || NeQ[n,1]) &&
  MemberQ[{1,-1,2,-2},1/q]

(* integration.rubiExtension09_03ComposedPositiveLattice *)
Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x_Symbol] :=
  With[{k=(m+1)/n,xx=x^n},
    With[{w=c+d*xx},
      With[{z=-(b/a)*w^q,t=a+b*w^q},
        ConditionalExpression[(e*x)^m*x/xx^k*(t^p/(1-z)^p)/(n*d^k)*
          Sum[With[{cc=Binomial[k-1,i]*(-c)^(k-1-i),aa=(i+1)/q},
            If[EqQ[cc,0],0,cc*(w^(i+1)/(i+1)*Hypergeometric2F1[-p,aa,aa+1,z])]],{i,0,k-1}],
          Unequal[x,0] && (Element[n,Integers] || Less[Abs[Arg[x]],Pi]) &&
          Unequal[e*x,0] && (Element[m,Integers] || Less[Abs[Arg[e*x]],Pi]) &&
          Unequal[w,0] && (Element[q,Integers] || Less[Abs[Arg[w]],Pi]) &&
          Unequal[t,0] && (Element[p,Integers] || Less[Abs[Arg[t]],Pi]) &&
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Not[MemberQ[Table[With[{cc=Binomial[k-1,i]*(-c)^(k-1-i),aa=(i+1)/q},
            NeQ[cc,0] && IntegerQ[aa] && LeQ[aa,0]],{i,0,k-1}],True]]]]]] /;
  FreeQ[{a,b,c,d,e,m,n,p,q},x] && NeQ[a*d*n*q,0] && IGtQ[(m+1)/n,0]

(* integration.rubiExtension09_03ComposedReciprocalSquareSplit *)
Int[(a_.+b_.*(c_.+d_.*x_^n_.)^(-2))^p_/x_,x_Symbol] :=
  With[{w=c+d*x^n},
    With[{v=1/w},
      With[{t=a+b*v^2},
        ConditionalExpression[-If[EqQ[c,0],Subst[Int[x^p/(x-a),x],x,t]/2,
          Subst[Int[x^p/(x-a),x],x,t]/2+
          c*Subst[Int[(a+b*x^2)^p/(1-c^2*x^2),x],x,v]+
          c^2/(2*b)*Subst[Int[x^p/(1-(c^2/b)*(x-a)),x],x,t]]/n,
          Unequal[x,0] && (Element[n,Integers] || Less[Abs[Arg[x]],Pi]) &&
          Unequal[w,0] && Unequal[1-c*v,0] && Unequal[1+c*v,0] &&
          Unequal[t,0] && (Element[p,Integers] || Less[Abs[Arg[t]],Pi])]]]] /;
  FreeQ[{a,b,c,d,n,p},x] && NeQ[b*d*n,0]

(* integration.rubiExtension09_03ComposedReciprocalSquare *)
Int[(a_.+b_.*(c_.+d_.*x_^n_.)^(-2))^p_/x_,x_Symbol] :=
  With[{w=c+d*x^n},
    With[{v=1/w},
      With[{t=a+b*v^2},
        ConditionalExpression[-Subst[Int[(a+b*x^2)^p/(x*(1-c*x)),x],x,v]/n,
          Unequal[x,0] && (Element[n,Integers] || Less[Abs[Arg[x]],Pi]) &&
          Unequal[w,0] && Unequal[1-c*v,0] &&
          Unequal[t,0] && (Element[p,Integers] || Less[Abs[Arg[t]],Pi])]]]] /;
  FreeQ[{a,b,c,d,n,p},x] && NeQ[d*n,0]

(* integration.rubiExtension09_03ComposedPolynomialLattice *)
Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x_Symbol] :=
  With[{k=(m+1)/n,w=c+d*x^n},
    ConditionalExpression[e^m/(n*d^k)*
      Subst[Int[(x-c)^(k-1)*(a+b*x^q)^p,x],x,w],
      Unequal[w,0] && (Element[q,Integers] || Less[Abs[Arg[w]],Pi]) &&
      Unequal[a+b*w^q,0] && (Element[p,Integers] || Less[Abs[Arg[a+b*w^q]],Pi])]] /;
  FreeQ[{a,b,c,d,e,m,n,p,q},x] && NeQ[d*e,0] && IGtQ[n,0] && IGtQ[(m+1)/n,0]

(* integration.rubiExtension09_03ComposedLattice *)
Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x_Symbol] :=
  With[{k=(m+1)/n,xx=x^n},
    With[{w=c+d*xx},
      ConditionalExpression[(e*x)^m*x/xx^k/(n*d^k)*
        Subst[Int[(x-c)^(k-1)*(a+b*x^q)^p,x],x,w],
        Unequal[x,0] && (Element[n,Integers] || Less[Abs[Arg[x]],Pi]) &&
        Unequal[e*x,0] && (Element[m,Integers] || Less[Abs[Arg[e*x]],Pi]) &&
        Unequal[w,0] && (Element[q,Integers] || Less[Abs[Arg[w]],Pi]) &&
        Unequal[a+b*w^q,0] && (Element[p,Integers] || Less[Abs[Arg[a+b*w^q]],Pi]) &&
        (GreaterEqual[k,1] || Unequal[w,c])]]] /;
  FreeQ[{a,b,c,d,e,m,n,p,q},x] && NeQ[d*n,0] && IntegerQ[(m+1)/n] && (NeQ[c,0] || NeQ[d,1] || NeQ[n,1])

(* integration.rubiExtension09_03ComposedSignedConic *)
Int[x_^m_.*(c_+d_.*Sqrt[a_+b_.*x_^2])^p_,x_Symbol] :=
  With[{r=Sqrt[a],u=Sqrt[a+b*x^2]},
    With[{y=x/Sqrt[u+r]},
      ConditionalExpression[2*Subst[Int[x^m*(r+b*x^2)*(2*r+b*x^2)^((m-1)/2)*(c+d*r+d*b*x^2)^p,x],x,y],
        Equal[r^2,a] && Unequal[a+b*x^2,0] && Less[Abs[Arg[a+b*x^2]],Pi] &&
        Unequal[u+r,0] && Less[Abs[Arg[u+r]],Pi] &&
        Unequal[c+d*u,0] && (Element[p,Integers] || Less[Abs[Arg[c+d*u]],Pi]) &&
        (GreaterEqual[m,0] || Unequal[x,0])]]] /;
  FreeQ[{a,b,c,d,m,p},x] && NeQ[b,0] && IntegerQ[m/2]

(* integration.rubiExtension09_03ComposedSignedConicAppell *)
Int[x_^m_.*(c_+d_.*Sqrt[a_+b_.*x_^2])^p_,x_Symbol] :=
  With[{r=Sqrt[a],u=Sqrt[a+b*x^2],hh=(m-1)/2},
    With[{y=x/Sqrt[u+r],v0=c+d*r},
      With[{z1=-(b/(2*r))*y^2,z2=-(d*b/v0)*y^2,v=v0+d*b*y^2,h=2*r+b*y^2},
        ConditionalExpression[2*(h^hh*v^p/((1-z1)^hh*(1-z2)^p))*
          (r*(y^(m+1)/(m+1)*AppellF1[(m+1)/2,-hh,-p,(m+3)/2,z1,z2])+
           b*(y^(m+3)/(m+3)*AppellF1[(m+3)/2,-hh,-p,(m+5)/2,z1,z2])),
          Equal[r^2,a] && Unequal[a+b*x^2,0] && Less[Abs[Arg[a+b*x^2]],Pi] &&
          Unequal[u+r,0] && Less[Abs[Arg[u+r]],Pi] &&
          Unequal[c+d*u,0] && (Element[p,Integers] || Less[Abs[Arg[c+d*u]],Pi]) &&
          (GreaterEqual[m,0] || Unequal[x,0]) &&
          Unequal[1-z1,0] && Less[Abs[Arg[1-z1]],Pi] && Unequal[1-z2,0] && Less[Abs[Arg[1-z2]],Pi]]]]] /;
  FreeQ[{a,b,c,d,m,p},x] && NeQ[b*a*(c+d*Sqrt[a]),0] && IntegerQ[m/2]

(* `x_^m_.` doesn't match an integrand without a power of x, so m = 0 has rules of its own. They hold at x = 0. *)
(* integration.rubiExtension09_03ComposedSignedConicUnweighted *)
Int[(c_+d_.*Sqrt[a_+b_.*x_^2])^p_,x_Symbol] :=
  With[{r=Sqrt[a],u=Sqrt[a+b*x^2]},
    With[{y=x/Sqrt[u+r]},
      ConditionalExpression[2*Subst[Int[(r+b*x^2)*(c+d*r+d*b*x^2)^p/Sqrt[2*r+b*x^2],x],x,y],
        Equal[r^2,a] && Unequal[a+b*x^2,0] && Less[Abs[Arg[a+b*x^2]],Pi] &&
        Unequal[u+r,0] && Less[Abs[Arg[u+r]],Pi] &&
        Unequal[c+d*u,0] && (Element[p,Integers] || Less[Abs[Arg[c+d*u]],Pi])]]] /;
  FreeQ[{a,b,c,d,p},x]

(* integration.rubiExtension09_03ComposedSignedConicAppellUnweighted *)
Int[(c_+d_.*Sqrt[a_+b_.*x_^2])^p_,x_Symbol] :=
  With[{r=Sqrt[a],u=Sqrt[a+b*x^2]},
    With[{y=x/Sqrt[u+r],v0=c+d*r},
      With[{z1=-(b/(2*r))*y^2,z2=-(d*b/v0)*y^2,v=v0+d*b*y^2,h=2*r+b*y^2},
        ConditionalExpression[2*(v^p*Sqrt[1-z1]/(Sqrt[h]*(1-z2)^p))*
          (r*(y*AppellF1[1/2,1/2,-p,3/2,z1,z2])+b*(y^3/3*AppellF1[3/2,1/2,-p,5/2,z1,z2])),
          Equal[r^2,a] && Unequal[a+b*x^2,0] && Less[Abs[Arg[a+b*x^2]],Pi] &&
          Unequal[u+r,0] && Less[Abs[Arg[u+r]],Pi] &&
          Unequal[c+d*u,0] && (Element[p,Integers] || Less[Abs[Arg[c+d*u]],Pi]) &&
          Unequal[1-z1,0] && Less[Abs[Arg[1-z1]],Pi] && Unequal[1-z2,0] && Less[Abs[Arg[1-z2]],Pi]]]]] /;
  FreeQ[{a,b,c,d,p},x] && NeQ[a*(c+d*Sqrt[a]),0]

(* integration.rubiExtension09_03ComposedLinearReciprocal *)
Int[x_^m_.*(a_.+b_./(c_+d_.*x_))^p_,x_Symbol] :=
  With[{t=a+b/(c+d*x),z1=-(d/c)*x,z2=-(a*d/(a*c+b))*x},
    ConditionalExpression[t^p/((1-z1)^(-p)*(1-z2)^p)*
      (x^(m+1)/(m+1)*AppellF1[m+1,p,-p,m+2,z1,z2]),
      Unequal[x,0] && Less[Abs[Arg[x]],Pi] && Unequal[c+d*x,0] &&
      Unequal[t,0] && (Element[p,Integers] || Less[Abs[Arg[t]],Pi]) &&
      Unequal[1-z1,0] && Less[Abs[Arg[1-z1]],Pi] && Unequal[1-z2,0] && Less[Abs[Arg[1-z2]],Pi]]] /;
  FreeQ[{a,b,c,d,m,p},x] && NeQ[c*(a*c+b),0] && Not[IntegerQ[m]]
