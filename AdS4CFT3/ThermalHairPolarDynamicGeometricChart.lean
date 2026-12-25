import AdS4CFT3.ThermalHairPolarRadialFlux

/-!
# The finite-hair geometric nonstatic master chart

In the original five-cell constrained Einstein–KG equations,
take the geometric gravitational field X=rC−sJ/(2z) and the
areal gauge-invariant scalar W=V−r p C. Define L=rZ−2s+λd and
T=L+2γr²p²s. The diagonal row determines H with denominator
T/(2r²), independent of frequency. Thus the four master slots
(X,W,C,P) give an exact reversible original-field chart for
z≠0 and T≠0, even with nonzero scalar gradient and force.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

structure Quad where
  grav : ℂ
  scalar : ℂ
  area : ℂ
  normal : ℂ

def ell (r d s Z lam : ℂ):=r*Z-2*s+lam*d
def total (r d s Z p γ lam : ℂ):=ell r d s Z lam+2*γ*r^2*p^2*s

def read (r s p z : ℂ) (w : Cell):Quad:=
  ⟨r*w 2-s*w 1/(2*z),w 3-r*p*w 2,w 2,w 4⟩

def hx (r d s Z p γ lam z : ℂ):=(Z*d*lam+4*z^2*r)/(s*total r d s Z p γ lam)
def hc (r d s Z p γ lam : ℂ):=
  -(Z^2*r^2+Z*d*lam*r-2*Z*r*s-2*d*lam*s-4*d*s)/(s*total r d s Z p γ lam)
def hv (r d s Z p b γ lam : ℂ):=2*γ*r*(Z*p*r-2*b*d*r+4*p*s)/total r d s Z p γ lam
def hp (r d s Z p γ lam : ℂ):=4*γ*p/total r d s Z p γ lam

def lapseRead (r d s Z p b γ lam z : ℂ) (u : Quad):ℂ:=
  hx r d s Z p γ lam z*u.grav+hc r d s Z p γ lam*u.area+
    hv r d s Z p b γ lam*(u.scalar+r*p*u.area)+hp r d s Z p γ lam*u.normal

def restore (r d s Z p b γ lam z : ℂ) (u : Quad):Cell:=
  pack (lapseRead r d s Z p b γ lam z u) (2*z*(r*u.area-u.grav)/s)
    u.area (u.scalar+r*p*u.area) u.normal

theorem master_diagonal_identity {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (tn : total r d s Z p γ lam≠0) (w : Cell):
    diagonal r d s Z p b γ lam z w=
      total r d s Z p γ lam/(2*r^2)*(w 0-lapseRead r d s Z p b γ lam z (read r s p z w)):=by
  dsimp [diagonal,offSlope,hamiltonLoad,lapseRead,read,hx,hc,hv,hp]
  let T:=total r d s Z p γ lam
  change _=T/(2*r^2)*(_-_)
  have t:T≠0:=tn
  field_simp [rn,sn,zn,tn,t]
  dsimp [T,total,ell]
  ring

theorem read_restore {s z : ℂ} (sn : s≠0) (zn : z≠0) (r d Z p b γ lam : ℂ) (u : Quad):
    read r s p z (restore r d s Z p b γ lam z u)=u:=by
  cases u
  simp only [read,restore,pack,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  congr 1 <;> field_simp [sn,zn] <;> ring

theorem restore_read {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (tn : total r d s Z p γ lam≠0) (w : Cell)
    (H : diagonal r d s Z p b γ lam z w=0):
    restore r d s Z p b γ lam z (read r s p z w)=w:=by
  have e:=master_diagonal_identity rn sn zn d Z p b γ lam tn w
  rw [H] at e
  have h:w 0=lapseRead r d s Z p b γ lam z (read r s p z w):=by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp e.symm).resolve_left
    exact div_ne_zero tn (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn))
  funext i
  fin_cases i
  · exact h.symm
  · dsimp [restore,read,pack];field_simp [sn,zn];ring
  · rfl
  · dsimp [restore,read,pack];ring
  · rfl

theorem restored_diagonal {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (tn : total r d s Z p γ lam≠0) (u : Quad):
    diagonal r d s Z p b γ lam z (restore r d s Z p b γ lam z u)=0:=by
  rw [master_diagonal_identity rn sn zn d Z p b γ lam tn,read_restore sn zn]
  simp [restore,pack]

theorem real_chart_positive {r d s Z p γ lam : ℝ}
    (rp : 0<r) (dp : 0<d) (sp : 0<s) (lp : 0<lam) (gp : 0≤γ)
    (enthalpy : 0<r^2*Z/2-r*s):
    0<r*Z-2*s+lam*d ∧ 0<r*Z-2*s+lam*d+2*γ*r^2*p^2*s:=by
  have g:0<r*Z-2*s:=by
    apply pos_of_mul_pos_right (a:=r) _ rp.le
    nlinarith
  have L:=add_pos g (mul_pos lp dp)
  exact ⟨L,add_pos_of_pos_of_nonneg L (by positivity)⟩

#print axioms master_diagonal_identity
#print axioms restore_read
#print axioms real_chart_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
