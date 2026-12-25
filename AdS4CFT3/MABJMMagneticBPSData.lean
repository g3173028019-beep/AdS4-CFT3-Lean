import AdS4CFT3.MABJMMagneticSuperpotential
/-! Substitute the positive simplex data into the *unrestricted*
magnetic superpotentials and their previously derived partials.
The flux sum/twist, cubic scalar constraint, hyper derivative,
and every vector derivative are evaluated analytically. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def m0 (g:ℝ):ℝ:=1/(2*g)
def m1 (g a b c:ℝ):ℝ:=m0 g*nu a (ps a b c)
def bpsW (a b c:ℝ):ℝ:=wMag (xi a b c) (xi b c a) (xi c a b) (ps a b c)
def bpsH (g a b c:ℝ):ℝ:=hMag (xi a b c) (xi b c a) (xi c a b) (m0 g)
  (m1 g a b c) (m1 g b c a) (m1 g c a b)
def bpsWLam (a b c:ℝ):ℝ:=wLam (xi a b c) (xi b c a) (xi c a b) (ps a b c)
def bpsHLam (g a b c:ℝ):ℝ:=hLam (xi a b c) (xi b c a) (xi c a b) (m0 g)
  (m1 g a b c) (m1 g b c a) (m1 g c a b)

theorem xi_yz {a b c:ℝ}(h:simplex a b c):
    xi b c a*xi c a b=1/a:=by
  have e:rootProd a b c^2=a*b*c:=sq_sqrt (by positivity [h.1,h.2.1,h.2.2.1])
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  unfold xi
  rw [root_cycle b c a,root_cycle a b c]
  field_simp [r.ne',h.1.ne']
  rw [e]
  ring

theorem xi_prod_cancel {a b c:ℝ}(h:simplex a b c):
    xi a b c/(xi a b c*xi b c a*xi c a b)=a:=by
  rw [xi_product h]
  unfold xi
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  field_simp [r.ne']

theorem m_flux_sum {g a b c:ℝ}(h:simplex a b c):
    m1 g a b c+m1 g b c a+m1 g c a b=m0 g:=by
  have h1:ps b c a=ps a b c:=by unfold ps;ring
  have h2:ps c a b=ps a b c:=by unfold ps;ring
  unfold m1
  rw [h1,h2,←mul_add,←mul_add,(flux_simplex h).2.2.2,mul_one]

theorem W_attractor {a b c:ℝ}(h:simplex a b c):bpsW a b c= -sqrt (1/rootProd a b c):=by
  have q:ps a b c<1:=(pair_le h).trans_lt (by norm_num)
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  have s:0<sqrt (1/rootProd a b c):=by positivity
  unfold bpsW wMag
  rw [show (2*ps a b c-1)*xi a b c*xi b c a*xi c a b=(2*ps a b c-1)*(xi a b c*xi b c a*xi c a b) by ring]
  simp_rw [xi_cubic h,xi_product h]
  field_simp [r.ne',s.ne',sub_ne_zero.mpr q.ne]
  rw [sq_sqrt (by positivity:0≤1/rootProd a b c)]
  field_simp [r.ne'] <;> ring

theorem WLam_attractor {a b c:ℝ}(h:simplex a b c):
    bpsWLam a b c=sqrt (1/rootProd a b c)*(ps a b c-a)/(1-ps a b c):=by
  have q:ps a b c<1:=(pair_le h).trans_lt (by norm_num)
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  have s:0<sqrt (1/rootProd a b c):=by positivity
  unfold bpsWLam wLam
  rw [show (2*ps a b c-1)*xi a b c*xi b c a*xi c a b=(2*ps a b c-1)*(xi a b c*xi b c a*xi c a b) by ring]
  simp_rw [xi_cubic h,xi_product h]
  unfold xi
  field_simp [r.ne',s.ne',sub_ne_zero.mpr q.ne]
  rw [sq_sqrt (by positivity:0≤1/rootProd a b c)]
  field_simp [r.ne']
  ring

theorem W_X_zero {a b c:ℝ}(h:simplex a b c):
    HasDerivAt (wMag (xi a b c) (xi b c a) (xi c a b)) 0 (ps a b c):=by
  have h₂:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h₃:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have d:=w_hyper_derivative (xi_pos h) (xi_pos h₂) (xi_pos h₃) (ne_of_lt ((pair_le h).trans_lt (by norm_num)))
  rw [←xi_cubic h,sub_self,zero_div] at d
  exact d

theorem H_attractor {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    bpsH g a b c=(1-ps a b c)/(2*g*ps a b c*sqrt (2/rootProd a b c)):=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  have s:0<sqrt (2/rootProd a b c):=by positivity
  have xy:xi a b c*xi b c a=1/c:=xi_yz h3
  have xz:xi a b c*xi c a b=1/b:=by rw [mul_comm];exact xi_yz h2
  have yz:=xi_yz h
  unfold bpsH hMag
  rw [show 2*xi a b c*xi b c a*xi c a b=2*(xi a b c*xi b c a*xi c a b) by ring,xi_product h]
  rw [show 2*(1/rootProd a b c)=2/rootProd a b c by ring]
  rw [mul_assoc (m1 g a b c),mul_assoc (m1 g b c a),mul_assoc (m1 g c a b),yz,xz,xy]
  unfold m1 m0 nu
  rw [e2,e3]
  field_simp [hg.ne',s.ne',h.1.ne',h.2.1.ne',h.2.2.1.ne',(pair_pos h).ne']
  ring_nf
  linarith [h.2.2.2]

theorem HLam_attractor {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    bpsHLam g a b c=(a-ps a b c)/(2*g*ps a b c*sqrt (2/rootProd a b c)):=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have r:0<rootProd a b c:=sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])
  have s:0<sqrt (2/rootProd a b c):=by positivity
  have xy:xi a b c*xi b c a=1/c:=xi_yz h3
  have xz:xi a b c*xi c a b=1/b:=by rw [mul_comm];exact xi_yz h2
  have yz:=xi_yz h
  unfold bpsHLam hLam
  rw [show 2*xi a b c*xi b c a*xi c a b=2*(xi a b c*xi b c a*xi c a b) by ring,xi_product h]
  rw [show 2*(1/rootProd a b c)=2/rootProd a b c by ring]
  rw [mul_assoc (m1 g a b c),mul_assoc (m1 g b c a),mul_assoc (m1 g c a b),yz,xz,xy]
  unfold m1 m0 nu
  rw [e2,e3]
  field_simp [hg.ne',s.ne',h.1.ne',h.2.1.ne',h.2.2.1.ne',(pair_pos h).ne']
  ring_nf
  linarith [h.2.2.2]

#print axioms W_attractor
#print axioms WLam_attractor
#print axioms H_attractor
#print axioms HLam_attractor
end AdS4CFT3.MABJM.Magnetic
