import AdS4CFT3.TwistedFaedoSphereVacua
/-! # Logarithmic Bethe Jacobian on the rank-two sphere fixture
The entry used here is the actual logarithmic derivative of the
scattering factor rather than a Hessian fitted to the final index.
The two reciprocal color pairs reduce the genuine four-by-four
Jacobian to a scalar in their symmetric coordinates.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex

def entry (x t:ℂ):ℂ:= -4*I*x*t/(x^2+t^2)

theorem node_reg {x t:ℂ} (l:x-I*t≠0) (r:x+I*t≠0):x^2+t^2≠0:=by
  have e:x^2+t^2=(x-I*t)*(x+I*t):=by ring_nf;rw [I_sq];ring
  rw [e];exact mul_ne_zero l r

/-- The logarithmic t-column in the logarithm of the pair factor. -/
theorem true_log_entry {x t:ℂ} (l:x-I*t≠0) (r:x+I*t≠0) :
    t*deriv (sct x) t/sct x t=entry x t := by
  let n:=fun y:ℂ=>x-I*y;let d:=fun y:ℂ=>x+I*y
  have fp:HasDerivAt (fun y:ℂ=>I*y) I t:=by simpa only [mul_one] using (hasDerivAt_id' t).const_mul I
  have nd:HasDerivAt n (-I) t:=fp.const_sub x
  have dd:HasDerivAt d I t:=fp.const_add x
  have der:=((nd.div dd r).pow 2).deriv
  change deriv (sct x) t= 2*(n t/d t)^(2-1)*((-I*d t-n t*I)/(d t)^2) at der
  have id:x^2+t^2=n t*d t:=by dsimp [n,d];ring_nf;rw [I_sq];ring
  have num:-I*d t-n t*I= -2*I*x:=by dsimp [d,n];ring
  have nn:n t≠0:=l;have dn:d t≠0:=r
  rw [der,num];change t*(2*(n t/d t)^(2-1)*((-2*I*x)/(d t)^2))/(n t/d t)^2=(-4*I*x*t)/(x^2+t^2)
  rw [id];norm_num only [Nat.reduceSub,pow_one]
  field_simp [nn,dn] <;>ring

theorem entry_inverse {x X t T:ℂ} (ux:x*X=1) (ut:t*T=1)
    (d:x^2+t^2≠0) (D:X^2+T^2≠0):entry X T=entry x t:=by
  have eq:X*T/(X^2+T^2)=x*t/(x^2+t^2):=(div_eq_div_iff D d).mpr (by
    linear_combination (x*T-X*t)*(ux.trans ut.symm))
  calc entry X T=(-4*I)*(X*T/(X^2+T^2)):=by unfold entry;ring
       _=(-4*I)*(x*t/(x^2+t^2)):=by rw [eq]
       _=entry x t:=by unfold entry;ring

theorem entry_product {x X t T:ℂ} (ux:x*X=1) (ut:t*T=1)
    (K:(x+X)^2+(t+T)^2-4≠0) :
    entry x t*entry x T= -16/((x+X)^2+(t+T)^2-4):=by
  let H:=(x+X)^2+(t+T)^2-4
  have xn:=mul_ne_zero_iff.mp (show x*X≠0 by rw [ux];norm_num)
  have id:(x^2+t^2)*(x^2+T^2)=x^2*H:=by
    dsimp [H];linear_combination (-t*T-x*X-2*x^2)*ux+(t*T+x*X-2*x^2)*ut
  unfold entry;rw [div_mul_div_comm,id]
  have num:(-4*I*x*t)*(-4*I*x*T)= -16*x^2:=by
    calc _=16*I^2*x^2*(t*T):=by ring
         _=_:=by rw [I_sq,ut];ring
  rw [num];change (-16*x^2)/(x^2*H)= -16/H
  have h:H≠0:=K;field_simp [h,xn.1]

def betheMatrix (u v w z:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1-u-v,0,u,v;0,1-w-z,w,z;-u,-w,1+u+w,0;-v,-z,0,1+v+z]

theorem reciprocal_det (u v:ℂ) : (betheMatrix u v v u).det=1-4*u*v := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,betheMatrix]
  norm_num [Fin.succAbove] <;>ring

def originalJacobian (x X t T:ℂ) :=
  (betheMatrix (entry x t) (entry x T) (entry X t) (entry X T)).det

theorem physical_sphere_jacobian {x X t T:ℂ} (A:Raw x X t T) :
    originalJacobian x X t T=1+64/((x+X)^2+(t+T)^2-4) := by
  obtain ⟨ux,ut,px,pt,aa⟩:=raw_chambers A
  let a:=x+X+I
  have D:=admissible_coordinates aa
  have H:(x+X)^2+(t+T)^2-4≠0:=by
    intro z;apply D.2.2;change 4-(a-I)^2-(a+I)^2=0
    rw [←px,←pt];linear_combination -z
  have reg(z)(hz:z∈({x,X}:Set ℂ))(y)(hy:y∈({t,T}:Set ℂ)):z^2+y^2≠0:=
    node_reg (A.regular z hz y hy).1 (A.regular z hz y hy).2
  have e:=entry_inverse ux ut (reg _ (by simp) _ (by simp)) (reg _ (by simp) _ (by simp))
  have f:=entry_inverse ux (mul_comm T t ▸ ut) (reg _ (by simp) _ (by simp)) (reg _ (by simp) _ (by simp))
  unfold originalJacobian;rw [e,f,reciprocal_det,show 4*entry x t*entry x T=4*(entry x t*entry x T) by ring,
    entry_product ux ut H];ring

#print axioms true_log_entry
#print axioms physical_sphere_jacobian
end AdS4CFT3.Twisted.FaedoSphere
