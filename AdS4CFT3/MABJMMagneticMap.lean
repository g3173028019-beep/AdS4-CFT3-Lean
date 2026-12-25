import AdS4CFT3.MABJMRCurrent
/-! Real hyperbolic magnetic mABJM attractors, parametrized by
the physical R-charge simplex instead of xi. From Bobev, Min,
Pilch arXiv:1801.03135 eqs. (5.9)-(5.11),(5.14):
x_i>0, x1+x2+x3=x1x2x3, Δ_i=x_i/(x1x2x3).
This leads to a simple quadratic magnetic-flux map, whose
surjectivity will be proved independently of numerical shooting. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Filter
open scoped Topology

def ps (a b c:ℝ):ℝ:=a*b+a*c+b*c
def simplex (a b c:ℝ):Prop:=0<a ∧ 0<b ∧ 0<c ∧ a+b+c=1
def nu (a p:ℝ):ℝ:=a*(1-p-a)/p

theorem pair_pos {a b c:ℝ}(h:simplex a b c):0<ps a b c:=by
  obtain ⟨ha,hb,hc,_⟩:=h;unfold ps;positivity

theorem pair_le {a b c:ℝ}(h:simplex a b c):ps a b c≤1/3:=by
  obtain ⟨ha,hb,hc,hs⟩:=h
  unfold ps
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),congrArg (fun z:ℝ=>z^2) hs]

theorem nu_alt {a b c:ℝ}(h:simplex a b c):
    nu a (ps a b c)=a*(b^2+b*c+c^2)/ps a b c:=by
  unfold nu ps
  have e:1=a+b+c:=h.2.2.2.symm
  rw [show 1-(a*b+a*c+b*c)-a=b^2+b*c+c^2 by nlinarith [congrArg (fun z:ℝ=>z*b) e,congrArg (fun z:ℝ=>z*c) e,e]]

theorem flux_simplex {a b c:ℝ}(h:simplex a b c):
    simplex (nu a (ps a b c)) (nu b (ps a b c)) (nu c (ps a b c)):=by
  have h₂:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h₃:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have p:=pair_pos h
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have z1:=nu_alt h
  have z2:=nu_alt h₂
  have z3:=nu_alt h₃
  rw [e2] at z2
  rw [e3] at z3
  rw [z1,z2,z3]
  refine ⟨?_,?_,?_,?_⟩
  · positivity [h.1,h.2.1,h.2.2.1]
  · positivity [h.1,h.2.1,h.2.2.1]
  · positivity [h.1,h.2.1,h.2.2.1]
  · field_simp [p.ne']
    unfold ps
    linear_combination (a*b+a*c+b*c)*(h.2.2.2)

def rootProd (a b c:ℝ):ℝ:=sqrt (a*b*c)
def xi (a b c:ℝ):ℝ:=a/rootProd a b c

theorem xi_pos {a b c:ℝ}(h:simplex a b c):0<xi a b c:=by
  unfold xi rootProd
  positivity [h.1,h.2.1,h.2.2.1]

theorem root_cycle (a b c:ℝ):rootProd b c a=rootProd a b c:=by unfold rootProd;congr 1;ring

theorem xi_product {a b c:ℝ}(h:simplex a b c):
    xi a b c*xi b c a*xi c a b=1/rootProd a b c:=by
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=sqrt_pos.mpr p
  unfold xi
  rw [root_cycle b c a,root_cycle a b c]
  field_simp [r.ne']
  unfold rootProd
  rw [sq_sqrt p.le]

theorem xi_cubic {a b c:ℝ}(h:simplex a b c):
    xi a b c+xi b c a+xi c a b=xi a b c*xi b c a*xi c a b:=by
  rw [xi_product h]
  unfold xi
  rw [root_cycle b c a,root_cycle a b c]
  rw [←add_div,←add_div,h.2.2.2]

def rawFlux (x y z:ℝ):ℝ:=(1+y/z+z/y)/(x*y+x*z+y*z)

theorem actual_flux_map {a b c:ℝ}(h:simplex a b c):
    rawFlux (xi a b c) (xi b c a) (xi c a b)=nu a (ps a b c):=by
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=sqrt_pos.mpr p
  have hp:=pair_pos h
  rw [nu_alt h]
  unfold rawFlux xi
  rw [root_cycle b c a,root_cycle a b c]
  have n: rootProd a b c^2=a*b*c:=sq_sqrt p.le
  unfold ps at hp ⊢
  field_simp [r.ne',h.1.ne',h.2.1.ne',h.2.2.1.ne',hp.ne']
  -- use the exact root identity
  rw [n];ring

#print axioms flux_simplex
#print axioms actual_flux_map
end AdS4CFT3.MABJM.Magnetic
