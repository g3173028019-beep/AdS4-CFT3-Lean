import AdS4CFT3.MABJMMagneticScalarDerivative
/-! Exact scalar stationarity at the actual magnetically charged
horizon reconstructed from the flux simplex. The partial derivatives
are taken with all magnetic charges and the horizon area held fixed,
not along the BPS attractor locus. Three vector scalars and the
radial hyper scalar thus satisfy their second-order EOM independently. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def pR (a b c:ℝ):ℝ:=1-ps a b c

theorem magFN_at {a b c:ℝ}(h:simplex a b c):
    magFN (xi a b c) (xi b c a) (xi c a b) (ps a b c)=
      2*(ps a b c-a)/rootProd a b c:=by
  unfold magFN
  rw [show (2*ps a b c-1)*xi a b c*xi b c a*xi c a b=(2*ps a b c-1)*(xi a b c*xi b c a*xi c a b) by ring]
  simp_rw [xi_cubic h,xi_product h]
  unfold xi
  ring

theorem magWN_at {a b c:ℝ}(h:simplex a b c):
    magWN (xi a b c) (xi b c a) (xi c a b) (ps a b c)= -2*pR a b c/rootProd a b c:=by
  unfold magWN pR
  rw [show (2*ps a b c-1)*xi a b c*xi b c a*xi c a b=(2*ps a b c-1)*(xi a b c*xi b c a*xi c a b) by ring]
  simp_rw [xi_cubic h,xi_product h]
  ring

theorem magHN_at {a b c:ℝ}(h:simplex a b c):
    magHN (xi a b c) (xi b c a) (xi c a b)=0:=by
  unfold magHN;rw [xi_cubic h];ring

theorem magD1_at {a b c:ℝ}(h:simplex a b c):
    magD1 (xi a b c) (xi b c a) (xi c a b) (ps a b c)=
      (2*ps a b c-1-a)/rootProd a b c:=by
  unfold magD1
  rw [show (2*ps a b c-1)*xi a b c*xi b c a*xi c a b=(2*ps a b c-1)*(xi a b c*xi b c a*xi c a b) by ring,xi_product h]
  unfold xi;ring

theorem magD2_at {a b c:ℝ}(h:simplex a b c):
    magD2 (xi a b c) (xi b c a) (xi c a b) (ps a b c)=
      (2*ps a b c-1+a)/rootProd a b c:=by
  unfold magD2
  rw [show (2*ps a b c-1)*xi a b c*xi b c a*xi c a b=(2*ps a b c-1)*(xi a b c*xi b c a*xi c a b) by ring,xi_product h]
  unfold xi;ring

theorem magPD_at {a b c:ℝ}(h:simplex a b c):
    magPD (xi a b c) (xi b c a) (xi c a b) (ps a b c)=
      8*pR a b c^2/rootProd a b c:=by
  unfold magPD pR
  rw [show 8*xi a b c*xi b c a*xi c a b=8*(xi a b c*xi b c a*xi c a b) by ring,xi_product h]
  ring

theorem magPN_at {a b c:ℝ}(h:simplex a b c):
    magPN (xi a b c) (xi b c a) (xi c a b) (ps a b c)=
      -8*pR a b c/(rootProd a b c)^2:=by
  have e:=original_attractor_potential h
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  rw [xi_real_potential (xi_pos h) (xi_pos h2) (xi_pos h3) ((pair_le h).trans_lt (by norm_num)).ne,horizon_potential_exact h] at e
  unfold magPotential at e
  rw [magPD_at h] at e
  have r:=root_pos h
  have q:0<pR a b c:=by unfold pR;linarith [pair_le h]
  apply (eq_div_iff (pow_ne_zero _ r.ne')).mpr
  have e1:magPN (xi a b c) (xi b c a) (xi c a b) (ps a b c)=
    (-1/(rootProd a b c*(1-ps a b c)))*(8*pR a b c^2/rootProd a b c):=
    (div_eq_iff (by positivity)).mp e
  rw [e1]
  unfold pR at q ⊢
  field_simp [r.ne',q.ne']

theorem scaled_potential_at {a b c:ℝ}(h:simplex a b c):
    HasDerivAt (fun s=>magPotential (xi a b c*(1+s)) (xi b c a) (xi c a b) (ps a b c))
    ((ps a b c^2+(pR a b c-a)^2-(pR a b c-b)^2-(pR a b c-c)^2)/
        (2*rootProd a b c*pR a b c^2)) 0:=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have r:=root_pos h
  have q:0<pR a b c:=by unfold pR;linarith [pair_le h]
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have d:=scaled_potential (xi_pos h) (xi_pos h2) (xi_pos h3) ((pair_le h).trans_lt (by norm_num)).ne
  unfold magDxNum at d
  have f2:=magFN_at h2
  have f3:=magFN_at h3
  rw [e2,root_cycle a b c] at f2
  rw [e3,root_cycle b c a,root_cycle a b c] at f3
  rw [magFN_at h,f2,f3,magD1_at h,magD2_at h,magHN_at h,magWN_at h,magPN_at h,magPD_at h] at d
  convert d using 1
  field_simp [r.ne',q.ne']
  unfold pR
  have hs:=h.2.2.2
  have sq: a^2+b^2+c^2=1-2*ps a b c:=by unfold ps;nlinarith [congrArg (fun x:ℝ=>x^2) hs]
  nlinarith [congrArg (fun x:ℝ=>x*ps a b c) hs,sq]

theorem hyper_potential_at {a b c:ℝ}(h:simplex a b c):
    HasDerivAt (magPotential (xi a b c) (xi b c a) (xi c a b)) 0 (ps a b c):=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have r:=root_pos h
  have q:0<pR a b c:=by unfold pR;linarith [pair_le h]
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have d:=hyper_potential (xi_pos h) (xi_pos h2) (xi_pos h3) ((pair_le h).trans_lt (by norm_num)).ne
  unfold magDXNum at d
  have f2:=magFN_at h2
  have f3:=magFN_at h3
  rw [e2,root_cycle a b c] at f2
  rw [e3,root_cycle b c a,root_cycle a b c] at f3
  rw [show 4*xi a b c*xi b c a*xi c a b=4*(xi a b c*xi b c a*xi c a b) by ring,
    show 12*xi a b c*xi b c a*xi c a b=12*(xi a b c*xi b c a*xi c a b) by ring,
    xi_product h,magFN_at h,f2,f3,magHN_at h,magWN_at h,magPN_at h,magPD_at h] at d
  convert d using 1
  have q':1-ps a b c≠0:=q.ne'
  field_simp [r.ne',q.ne',q']
  unfold pR
  linear_combination (8*(1-ps a b c))*h.2.2.2

#print axioms scaled_potential_at
#print axioms hyper_potential_at
end AdS4CFT3.MABJM.Magnetic
