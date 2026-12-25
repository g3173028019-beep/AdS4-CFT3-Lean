import AdS4CFT3.TwistedFlavorLevelTwoSignSectors
/-! # Exact two-eigenvalue solution of the signed Bethe system
Order each gauge tuple by its actual positive then negative half-row
sign. The two common products are −1. The differences d,e and sums x,t
then obey two scalar transfer equations. Every nonfixed branch has
d+e=−2, de=4, and (d+1)^2=−3; no spurious repeated-root branches survive. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex

abbrev Oriented (a A b B:ℂ):Prop:=Signs a A b B 1 (-1) 1 (-1)

private theorem divide_signed_pair {a A w T:ℂ}(an:a≠0)(An:A≠0)
    (p:Row w 1 a (a*A) T)(n:Row w (-1) A (a*A) T):
    (a-1)*(a-A)=w*T*(a+1) ∧ -(A+1)*(a-A)=w*T*(A-1):=by
  unfold Row at p n
  constructor
  · apply mul_left_cancel₀ an;linear_combination p
  · apply mul_left_cancel₀ An;linear_combination n

private theorem split_product {a A w T:ℂ}(ne:a≠A)
    (p:(a-1)*(a-A)=w*T*(a+1))(n:-(A+1)*(a-A)=w*T*(A-1)):
    a*A= -1:=by
  have e:(a-A)*(2*(a*A+1))=0:=by linear_combination (A-1)*p-(a+1)*n
  have z:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  linear_combination z/2

theorem oriented_data {a A b B:ℂ}(s:Oriented a A b B):
    a*A= -1 ∧ b*B= -1 ∧
    (a-1)*(a-A)=I*(b+B)*(a+1) ∧ -(A+1)*(a-A)=I*(b+B)*(A-1) ∧
    (b-1)*(b-B)= -I*(a+A)*(b+1) ∧ -(B+1)*(b-B)= -I*(a+A)*(B-1):=by
  have eq: a*A=b*B:=(only_split_signs s).2.2
  have L:=divide_signed_pair s.a_ne s.A_ne (eq.symm ▸ s.lower) (eq.symm ▸ s.lower')
  have U:=divide_signed_pair s.b_ne s.B_ne (eq ▸ s.upper) (eq ▸ s.upper')
  have P:=split_product s.sep L.1 L.2
  exact ⟨P,eq.symm.trans P,L.1,L.2,U⟩

structure Moments (d e x t:ℂ):Prop where
  ds:d≠0
  es:e≠0
  xs:x^2=d^2-4
  ts:t^2=e^2-4
  first:x*d=I*t*(d+2)
  second:t*e= -I*x*(e+2)

private theorem remove_signed {a A w T:ℂ}(an:a≠0)(prod:a*A= -1)
    (p:(a-1)*(a-A)=w*T*(a+1)):(a+A)*(a-A)=w*T*((a-A)+2):=by
  apply mul_left_cancel₀ an
  linear_combination (a+1)*p+(a-A+w*T)*prod

theorem oriented_moments {a A b B:ℂ}(s:Oriented a A b B):
    Moments (a-A) (b-B) (a+A) (b+B):=by
  obtain ⟨p,q,lo,_,hi,_⟩:=oriented_data s
  exact ⟨sub_ne_zero.mpr s.sep,sub_ne_zero.mpr s.tep,by linear_combination 4*p,
    by linear_combination 4*q,remove_signed s.a_ne p lo,remove_signed s.b_ne q hi⟩

private theorem zero_node {a A w T:ℂ}(nw:w≠0)(dist:a≠A)(prod:a*A= -1)(x:a+A=0)
    (p:(a-1)*(a-A)=w*T*(a+1)):a=1 ∧ A= -1 ∧ T=0:=by
  have a2:a^2=(1:ℂ)^2:=by linear_combination a*x-prod
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a2 with yes|no
  · subst a
    refine ⟨rfl,by linear_combination x,?_⟩
    have e:w*T=0:=by linear_combination -p/2
    exact (mul_eq_zero.mp e).resolve_left nw
  · have d:a-A=0:=by rw [no] at p ⊢;linear_combination -p/2
    exact False.elim (dist (sub_eq_zero.mp d))

theorem zero_node_fixed {a A b B:ℂ}(s:Oriented a A b B)(zero:a+A=0 ∨ b+B=0):
    a=1 ∧ A= -1 ∧ b=1 ∧ B= -1:=by
  obtain ⟨p,q,l,_,u,_⟩:=oriented_data s
  rcases zero with X|T
  · obtain ⟨a1,A1,t⟩:=zero_node I_ne_zero s.sep p X l
    obtain ⟨b1,B1,_⟩:=zero_node (neg_ne_zero.mpr I_ne_zero) s.tep q t u
    exact ⟨a1,A1,b1,B1⟩
  · obtain ⟨b1,B1,x⟩:=zero_node (neg_ne_zero.mpr I_ne_zero) s.tep q T u
    obtain ⟨a1,A1,_⟩:=zero_node I_ne_zero s.sep p x l
    exact ⟨a1,A1,b1,B1⟩

theorem free_moments {d e x t:ℂ}(s:Moments d e x t)(xn:x≠0)(tn:t≠0):
    e= -2-d ∧ d^2+2*d+4=0 ∧ d*e=4 ∧ d^2+e^2= -4 ∧ x*d= -I*t*e:=by
  have p:(x*t)*(d*e-(d+2)*(e+2))=0:=by
    linear_combination (t*e)*s.first+(I*t*(d+2))*s.second-(x*t*(d+2)*(e+2))*Complex.I_sq
  have small:=(mul_eq_zero.mp p).resolve_left (mul_ne_zero xn tn)
  have E:e= -2-d:=by linear_combination -small/2
  have tx:x*d= -I*t*e:=by linear_combination s.first+I*t*E
  have sq: x^2*d^2= -(t^2*e^2):=by rw [←mul_pow,tx,mul_pow,mul_pow,neg_sq,Complex.I_sq];ring
  have quart:d^2*(d^2-4)+e^2*(e^2-4)=0:=by rw [←s.xs,←s.ts];linear_combination sq
  rw [E] at quart
  have f:(2*d*(d+2))*(d^2+2*d+4)=0:=by linear_combination quart
  have nonzero:d+2≠0:=by intro z;apply s.es;linear_combination E-z
  have value:=(mul_eq_zero.mp f).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) s.ds) nonzero)
  exact ⟨E,value,by linear_combination d*E-value,by linear_combination (e-2-d)*E+2*value,tx⟩

/-- Exact necessary alternatives, in the unique ordering by row signs. -/
theorem oriented_fixed_or_two_branches {a A b B:ℂ}(s:Oriented a A b B):
    (a=1 ∧ A= -1 ∧ b=1 ∧ B= -1) ∨
    ((a-A+1)^2= -3 ∧ (b-B)= -2-(a-A) ∧ (a-A)*(b-B)=4 ∧ (a-A)^2+(b-B)^2= -4 ∧
      (a+A)*(a-A)= -I*(b+B)*(b-B)):=by
  by_cases zero:a+A=0 ∨ b+B=0
  · exact Or.inl (zero_node_fixed s zero)
  · obtain ⟨x,t⟩:=not_or.mp zero
    obtain ⟨E,D,P,S,T⟩:=free_moments (oriented_moments s) x t
    exact Or.inr ⟨by linear_combination D,E,P,S,T⟩

#print axioms oriented_fixed_or_two_branches
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
