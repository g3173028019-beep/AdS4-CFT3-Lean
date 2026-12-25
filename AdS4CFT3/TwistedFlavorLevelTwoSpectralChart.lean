import AdS4CFT3.TwistedFlavorLevelTwoSplitRoots
/-! # Converse spectral chart for every free N=k=2 equal-flavor vacuum
The quadratic labels solve both original signed node equations, not
only their product. All four matter edges and both Weyl discriminants
are nonzero. The signed coordinates provide a unique inverse. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex

structure Free where
  d:ℂ
  x:ℂ
  quad:d^2+2*d+4=0
  gap:x^2=d^2-4

def Free.e (c:Free):ℂ:= -2-c.d
def Free.t (c:Free):ℂ:=I*c.x*c.d/c.e
def Free.a (c:Free):ℂ:=(c.x+c.d)/2
def Free.A (c:Free):ℂ:=(c.x-c.d)/2
def Free.b (c:Free):ℂ:=(c.t+c.e)/2
def Free.B (c:Free):ℂ:=(c.t-c.e)/2

theorem spectral_pair (c:Free):c.d*c.e=4 ∧ c.e^2+2*c.e+4=0 ∧ c.d^2+c.e^2= -4:=by
  simp only [Free.e];exact ⟨by linear_combination -c.quad,by linear_combination c.quad,by linear_combination 2*c.quad⟩

private theorem not_special {z:ℂ}(q:z^2+2*z+4=0):z≠0 ∧ z≠2 ∧ z≠ -2:=by
  refine ⟨?_,?_,?_⟩ <;>intro e <;>rw [e] at q <;>norm_num at q

theorem spectral_complement (c:Free):c.t^2=c.e^2-4 ∧ c.x*c.d= -I*c.t*c.e ∧ c.x≠0 ∧ c.t≠0:=by
  have D:=not_special c.quad
  have E:=not_special (spectral_pair c).2.1
  have quart:c.d^2*(c.d^2-4)+c.e^2*(c.e^2-4)=0:=by
    dsimp [Free.e];linear_combination 2*c.d*(c.d+2)*c.quad
  have dn:c.x≠0:=by
    intro z;have q:=c.gap;rw [z] at q
    have s:c.d^2=(2:ℂ)^2:=by linear_combination -q
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp s).elim D.2.1 D.2.2
  refine ⟨?_,?_,dn,div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero dn) D.1) E.1⟩
  · rw [Free.t,div_pow,mul_pow,mul_pow,I_sq,c.gap]
    apply (div_eq_iff (pow_ne_zero _ E.1)).mpr
    linear_combination -quart
  · unfold Free.t;field_simp [E.1];linear_combination c.d*I_sq

theorem free_coordinates (c:Free):c.a*c.A= -1 ∧ c.b*c.B= -1 ∧
    c.a-c.A=c.d ∧ c.b-c.B=c.e ∧ c.a+c.A=c.x ∧ c.b+c.B=c.t:=by
  have n:=spectral_complement c
  unfold Free.a Free.A Free.b Free.B
  exact ⟨by linear_combination c.gap/4,by linear_combination n.1/4,by ring,by ring,by ring,by ring⟩

theorem actual_edge_product {a A b B:ℂ}(p:a*A= -1)(q:b*B= -1):
    (a^2+b^2)*(a^2+B^2)=a^2*((a-A)^2+(b-B)^2-4):=by
  linear_combination ((a*A)+(b*B))*(q-p)+2*a^2*(p+q)

theorem all_free_edges (c:Free):c.a^2+c.b^2≠0 ∧ c.a^2+c.B^2≠0 ∧ c.A^2+c.b^2≠0 ∧ c.A^2+c.B^2≠0:=by
  obtain ⟨p,q,d,e,_,_⟩:=free_coordinates c
  have a:c.a≠0:=by intro z;rw [z,zero_mul] at p;norm_num at p
  have A:c.A≠0:=by intro z;rw [z,mul_zero] at p;norm_num at p
  have f:=actual_edge_product p q
  have t:=actual_edge_product (mul_comm c.A c.a ▸ p) q
  rw [d,e,(spectral_pair c).2.2] at f
  rw [show c.A-c.a= -c.d by linear_combination -d,neg_sq,e,(spectral_pair c).2.2] at t
  have fz:(c.a^2+c.b^2)*(c.a^2+c.B^2)≠0:=f ▸ mul_ne_zero (pow_ne_zero 2 a) (by norm_num)
  have tz:(c.A^2+c.b^2)*(c.A^2+c.B^2)≠0:=t ▸ mul_ne_zero (pow_ne_zero 2 A) (by norm_num)
  exact ⟨left_ne_zero_of_mul fz,right_ne_zero_of_mul fz,left_ne_zero_of_mul tz,right_ne_zero_of_mul tz⟩

private theorem reconstruct_signed_rows {a A w T:ℂ}(P:a*A= -1)(ne:a-A≠ -2)
    (m:(a+A)*(a-A)=w*T*((a-A)+2)):
    Row w 1 a (a*A) T ∧ Row w (-1) A (a*A) T:=by
  have an:a+1≠0:=by
    intro z;apply ne;linear_combination (1-A)*z+P
  have An:A-1≠0:=by
    intro z;apply ne;linear_combination P-(1+a)*z
  have l:(a+1)*((a-1)*(a-A)-w*T*(a+1))=0:=by
    linear_combination a*m-((a-A)+w*T)*P
  have u:(A-1)*(-(A+1)*(a-A)-w*T*(A-1))=0:=by
    linear_combination -A*m+((a-A)-w*T)*P
  have ll:=(mul_eq_zero.mp l).resolve_left an
  have uu:=(mul_eq_zero.mp u).resolve_left An
  unfold Row
  exact ⟨by linear_combination a*ll,by linear_combination A*uu⟩

theorem spectral_realizes_signed (c:Free):Oriented c.a c.A c.b c.B:=by
  obtain ⟨p,q,d,e,x,t⟩:=free_coordinates c
  have C:=spectral_complement c
  have D:=not_special c.quad
  have E:=not_special (spectral_pair c).2.1
  have transfer:c.t*c.e= -I*c.x*(c.e+2):=by
    dsimp only [Free.e] at C ⊢
    linear_combination -I*C.2.1+((c.t*(-2-c.d))*I_sq)
  have lo:=reconstruct_signed_rows p (d ▸ D.2.2) (w:=I) (T:=c.b+c.B)
    (by rw [x,d,t];dsimp only [Free.e] at C;linear_combination C.2.1)
  have hi:=reconstruct_signed_rows q (e ▸ E.2.2) (w:= -I) (T:=c.a+c.A)
    (by rw [t,e,x];exact transfer)
  have pn:c.a*c.A≠0:=p ▸ (by norm_num)
  have qn:c.b*c.B≠0:=q ▸ (by norm_num)
  have same:c.a*c.A=c.b*c.B:=p.trans q.symm
  exact ⟨left_ne_zero_of_mul pn,right_ne_zero_of_mul pn,left_ne_zero_of_mul qn,right_ne_zero_of_mul qn,
    sub_ne_zero.mp (d ▸ D.1),sub_ne_zero.mp (e ▸ E.1),(all_free_edges c).1,by norm_num,by norm_num,by norm_num,by norm_num,
    same ▸ lo.1,same ▸ lo.2,same.symm ▸ hi.1,same.symm ▸ hi.2,by rw [same]⟩

#print axioms spectral_realizes_signed
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
