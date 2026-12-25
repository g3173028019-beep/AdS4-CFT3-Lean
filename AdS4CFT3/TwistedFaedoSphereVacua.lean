import AdS4CFT3.TwistedFaedoSpherePairClassification
/-! # Converse, pole removal, and completeness up to the rank-two Weyl action
At the physical unit-circle point y=i, the elementary symmetric
coordinates satisfy an ordinary quadratic. Both roots give regular
solutions of the original multiplicative equations. For each root
the four labeled representatives form just one Weyl orbit.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex

theorem pole_product {x X t T c:ℂ} (ux:x*X=1) (ut:t*T=1) (cc:c^2= -1) :
    (x+c*t)*(x+c*T)*(X+c*t)*(X+c*T)=4-(x+X)^2-(t+T)^2:=by
  have z(a b:ℂ)(u:a*b=1):(a+c*t)*(a+c*T)=a*((a-b)+c*(t+T)):=by
    calc _=a^2+c*a*(t+T)+(t*T)*c^2:=by ring
         _=a*((a-b)+c*(t+T)):=by rw [ut,cc];linear_combination u
  calc _=((x+c*t)*(x+c*T))*((X+c*t)*(X+c*T)):=by ring
       _=x*((x-X)+c*(t+T))*(X*((X-x)+c*(t+T))):=by rw [z _ _ ux,z _ _ (mul_comm X x ▸ ux)]
       _=(x*X)*(c^2*(t+T)^2-(x-X)^2):=by ring
       _=_:=by rw [ux,cc];linear_combination 4*ux

theorem inverse_pair_equation {x X c:ℂ} (u:x*X=1)
    (E:(x+X)^2-4+c^2=2*c*(x+X+2)) (g:(x-X)+c≠0):
    x*(((x-X)-c)/((x-X)+c))^2=1:=by
  have z:x*((x-X)-c)^2=((x-X)+c)^2:=by
    linear_combination (x-1)*E+(-4*x+4*c+4)*u
  rw [div_pow,←mul_div_assoc,z,div_self (pow_ne_zero 2 g)]

theorem radial_sqrt (p:ℂ) : ∃x X:ℂ,x+X=p ∧ x*X=1:=by
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (p^2-4) (by norm_num:0<2)
  exact ⟨(p+d)/2,(p-d)/2,by ring,by linear_combination -(1/4:ℂ)*hd⟩

theorem same_weyl_pair {a b c d:ℂ} (s:a+b=c+d) (p:a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c):=by
  have z:(a-c)*(a-d)=0:=by linear_combination a*s-p
  rcases mul_eq_zero.mp z with ac|ad
  · left;exact ⟨sub_eq_zero.mp ac,by linear_combination s-ac⟩
  · right;exact ⟨sub_eq_zero.mp ad,by linear_combination s-ad⟩

theorem branch_values {a:ℂ} (h:a^2+4*a+1=0) : a= -2+(Real.sqrt 3:ℝ) ∨ a= -2-(Real.sqrt 3:ℝ):=by
  have r:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have e:(a-(-2+(Real.sqrt 3:ℝ)))*(a-(-2-(Real.sqrt 3:ℝ)))=0:=by linear_combination h-r
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

theorem admissible_coordinates {a:ℂ} (h:a^2+4*a+1=0) :
    (a-I)^2≠4 ∧ (a+I)^2≠4 ∧ 4-(a-I)^2-(a+I)^2≠0 := by
  have r:=branch_values h
  have on(b:ℝ)(eq:a=(b:ℂ)):
      (a-I)^2≠4 ∧ (a+I)^2≠4 ∧ 4-(a-I)^2-(a+I)^2≠0:=by
    have eqr:b^2+4*b+1=0:=by rw [eq] at h;exact_mod_cast h
    have bn:b≠0:=by intro z;rw [z] at eqr;norm_num at eqr
    rw [eq]
    constructor
    · intro e;have l:=congrArg Complex.im e;norm_num [pow_two,Complex.mul_im] at l;exact bn (by linarith)
    constructor
    · intro e;have l:=congrArg Complex.im e;norm_num [pow_two,Complex.mul_im] at l;exact bn (by linarith)
    · intro e;have l:=congrArg Complex.re e;norm_num [pow_two,Complex.mul_re] at l
      have eqb:b= -1:=by nlinarith only [l,eqr]
      rw [eqb] at eqr;norm_num at eqr
  rcases r with z|z
  · exact on (-2+Real.sqrt 3) (by push_cast;exact z)
  · exact on (-2-Real.sqrt 3) (by push_cast;exact z)

theorem class_realizes {a x X t T:ℂ} (h:a^2+4*a+1=0)
    (px:x+X=a-I) (pt:t+T=a+I) (ux:x*X=1) (ut:t*T=1) :
    Raw x X t T := by
  have adm:=admissible_coordinates h
  let p:=x+X;let q:=t+T
  have pole:4-p^2-q^2≠0:=by dsimp [p,q];rw [px,pt];exact adm.2.2
  have prod:=pole_product (x:=x) (X:=X) (t:=t) (T:=T) ux ut I_sq
  have regPlus:(x+I*t)*(x+I*T)*(X+I*t)*(X+I*T)≠0:=by rw [prod];exact pole
  have pp:=mul_ne_zero_iff.mp regPlus;have pp':=mul_ne_zero_iff.mp pp.1;have pp'':=mul_ne_zero_iff.mp pp'.1
  have prod':=pole_product (x:=x) (X:=X) (t:=t) (T:=T) ux ut (show (-I)^2= -1 by rw [neg_sq,I_sq])
  have regMinus:(x-I*t)*(x-I*T)*(X-I*t)*(X-I*T)≠0:=by
    simp only [neg_mul,←sub_eq_add_neg] at prod';rw [prod'];exact pole
  have mm:=mul_ne_zero_iff.mp regMinus;have mm':=mul_ne_zero_iff.mp mm.1;have mm'':=mul_ne_zero_iff.mp mm'.1
  have xn:=mul_ne_zero_iff.mp (show x*X≠0 by rw [ux];norm_num)
  have tn:=mul_ne_zero_iff.mp (show t*T≠0 by rw [ut];norm_num)
  have E:p^2-4+(I*q)^2=2*(I*q)*(p+2):=by
    dsimp [p,q];rw [px,pt];linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) (-2*I)*h
  have F:q^2-4+(-I*p)^2=2*(-I*p)*(q+2):=by
    dsimp [p,q];rw [px,pt];linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) (2*I)*h
  have gap(x X c:ℂ)(u:x*X=1)(H:(x+X)^2-4-c^2≠0):(x-X)+c≠0:=by
    intro z;apply H;linear_combination (x-X-c)*z+4*u
  have w(x X t T:ℂ)(u:x*X=1)(pp:(x+X)^2-4-(I*(t+T))^2≠0)
      (F:(x+X)^2-4+(I*(t+T))^2=2*(I*(t+T))*(x+X+2)) :
      x*(((x-X)-I*(t+T))/((x-X)+I*(t+T)))^2=1:=inverse_pair_equation u F (gap _ _ _ u pp)
  have pp0:p^2-4-(I*q)^2≠0:=by rw [mul_pow,I_sq];intro z;apply pole;linear_combination -z
  have qq0:q^2-4-(-I*p)^2≠0:=by rw [mul_pow,neg_sq,I_sq];intro z;apply pole;linear_combination -z
  have ux':X*x=1:=mul_comm X x ▸ ux;have ut':T*t=1:=mul_comm T t ▸ ut
  have F':(T+t)^2-4+(-I*(x+X))^2=2*(-I*(x+X))*(T+t+2):=by rw [add_comm T t];exact F
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z;apply adm.1;rw [←px];linear_combination (x-X)* (sub_eq_zero.mpr z)+4*ux
  · intro z;apply adm.2.1;rw [←pt];linear_combination (t-T)* (sub_eq_zero.mpr z)+4*ut
  · rw [mul_assoc,row_scatter_reduction (ux.trans ut.symm) xn.1 pp''.1 pp''.2]
    exact w _ _ _ _ ux pp0 E
  · rw [mul_assoc,row_scatter_reduction (ux'.trans ut.symm) xn.2 pp'.2 pp.2]
    apply w _ _ _ _ ux' <;>rw [add_comm X x] <;>assumption
  · rw [mul_assoc,col_scatter_reduction (ux.trans ut.symm) tn.1 pp''.1 pp'.2]
    simpa only [neg_mul,sub_eq_add_neg,neg_neg] using (inverse_pair_equation ut F (gap _ _ _ ut qq0))
  · rw [mul_assoc,col_scatter_reduction (ux.trans ut'.symm) tn.2 pp''.2 pp.2]
    simpa only [neg_mul,sub_eq_add_neg,neg_neg] using
      (inverse_pair_equation ut' F' (gap _ _ _ ut' (by rw [add_comm T t];exact qq0)))
  · intro z hz y hy;rcases (show z=x ∨ z=X by simpa using hz) with rfl|rfl <;>
      rcases (show y=t ∨ y=T by simpa using hy) with rfl|rfl
    exacts [⟨mm''.1,pp''.1⟩,⟨mm''.2,pp''.2⟩,⟨mm'.2,pp'.2⟩,⟨mm.2,pp.2⟩]

theorem rank_two_orbit_bijection (a:ℂ) :
    (∃x X t T:ℂ,Raw x X t T ∧ x+X=a-I ∧ t+T=a+I) ↔ a^2+4*a+1=0 := by
  constructor
  · rintro ⟨x,X,t,T,A,px,_⟩;have h:=(raw_chambers A).2.2.2.2;simpa [px] using h
  · intro h;obtain ⟨x,X,px,ux⟩:=radial_sqrt (a-I);obtain ⟨t,T,pt,ut⟩:=radial_sqrt (a+I)
    exact ⟨x,X,t,T,class_realizes h px pt ux ut,px,pt⟩

#print axioms rank_two_orbit_bijection
end AdS4CFT3.Twisted.FaedoSphere
