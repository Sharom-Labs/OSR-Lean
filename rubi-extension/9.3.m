(* Extends 9 Miscellaneous/9.3 Miscellaneous integration rules.m.
   These rules are not part of released Rubi. Keep productive released substitutions and lower-dimensional terminals first. *)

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
