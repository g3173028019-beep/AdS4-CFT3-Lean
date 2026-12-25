import AdS4CFT3.MABJMMagneticBPSData
/-! All first-order BPS near-horizon equations at the obtained
positive magnetic attractors, with the actual f/h warp factors,
U(1)_m neutral magnetic flux and nonzero hypermultiplet. Uses
the unconstrained derivatives of (5.5),(5.8) from the previous
module and evaluates the equations (5.7) at constant scalars. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

theorem root_pos {a b c:ℝ}(h:simplex a b c):0<rootProd a b c:=
  sqrt_pos.mpr (by positivity [h.1,h.2.1,h.2.2.1])

theorem root_two {a b c:ℝ}(h:simplex a b c):
    sqrt (2/rootProd a b c)=sqrt 2*sqrt (1/rootProd a b c):=by
  rw [show (2:ℝ)/rootProd a b c=2*(1/rootProd a b c) by ring,sqrt_mul (by norm_num:(0:ℝ)≤2)]

theorem reciprocal_root {a b c:ℝ}(h:simplex a b c):
    sqrt (1/rootProd a b c)^2=1/rootProd a b c:=sq_sqrt (by positivity [root_pos h])

theorem magnetic_h_BPS {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    g/sqrt 2*bpsW a b c+bpsH g a b c/horizonH2 g a b c=0:=by
  have r:=root_pos h
  have p:=pair_pos h
  have q:0<1-ps a b c:=by linarith [pair_le h]
  have s:0<sqrt (1/rootProd a b c):=by positivity
  have t:0<sqrt (2:ℝ):=by positivity
  rw [W_attractor h,H_attractor hg h,root_two h]
  unfold horizonH2
  field_simp [hg.ne',r.ne',p.ne',q.ne',s.ne',t.ne']
  rw [reciprocal_root h]
  field_simp [r.ne']
  ring

theorem magnetic_scalar_BPS {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    g/sqrt 2*bpsWLam a b c+bpsHLam g a b c/horizonH2 g a b c=0:=by
  have r:=root_pos h
  have p:=pair_pos h
  have q:0<1-ps a b c:=by linarith [pair_le h]
  have s:0<sqrt (1/rootProd a b c):=by positivity
  have t:0<sqrt (2:ℝ):=by positivity
  rw [WLam_attractor h,HLam_attractor hg h,root_two h]
  unfold horizonH2
  field_simp [hg.ne',r.ne',p.ne',q.ne',s.ne',t.ne']
  rw [reciprocal_root h]
  field_simp [r.ne']
  ring

theorem horizonF_positive_root {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    sqrt (horizonF2 g a b c)=1/(g*sqrt (2/rootProd a b c)):=by
  have r:=root_pos h
  have s:0<sqrt (2/rootProd a b c):=by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (regular_data hg.ne' h).1.le,div_pow,mul_pow,sq_sqrt (by positivity:0≤2/rootProd a b c)]
  unfold horizonF2
  field_simp [hg.ne',r.ne']

theorem magnetic_f_BPS {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    sqrt (horizonF2 g a b c)*(g/sqrt 2*bpsW a b c-bpsH g a b c/horizonH2 g a b c)= -1:=by
  have e:=magnetic_h_BPS hg h
  have hh:bpsH g a b c/horizonH2 g a b c= -(g/sqrt 2*bpsW a b c):=by linarith
  rw [hh,horizonF_positive_root hg h,W_attractor h,root_two h]
  have s:0<sqrt (1/rootProd a b c):=by positivity [root_pos h]
  have t:0<sqrt (2:ℝ):=by positivity
  field_simp [hg.ne',s.ne',t.ne']
  rw [sq_sqrt (by norm_num:(0:ℝ)≤2)]
  ring

theorem magnetic_twist {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    m0 g=m1 g a b c+m1 g b c a+m1 g c a b ∧
    g*(m0 g+m1 g a b c+m1 g b c a+m1 g c a b)=1:=by
  have e:=m_flux_sum (g:=g) h
  refine ⟨e.symm,?_⟩
  rw [show m0 g+m1 g a b c+m1 g b c a+m1 g c a b=m0 g+(m1 g a b c+m1 g b c a+m1 g c a b) by ring,e]
  unfold m0
  field_simp [hg.ne'] <;> norm_num

theorem full_bps_horizon {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    g/sqrt 2*bpsW a b c+bpsH g a b c/horizonH2 g a b c=0 ∧
    sqrt (horizonF2 g a b c)*(g/sqrt 2*bpsW a b c-bpsH g a b c/horizonH2 g a b c)= -1 ∧
    g/sqrt 2*bpsWLam a b c+bpsHLam g a b c/horizonH2 g a b c=0 ∧
    g/sqrt 2*bpsWLam b c a+bpsHLam g b c a/horizonH2 g b c a=0 ∧
    g/sqrt 2*bpsWLam c a b+bpsHLam g c a b/horizonH2 g c a b=0 ∧
    HasDerivAt (wMag (xi a b c) (xi b c a) (xi c a b)) 0 (ps a b c) ∧
    m0 g=m1 g a b c+m1 g b c a+m1 g c a b :=
  ⟨magnetic_h_BPS hg h,magnetic_f_BPS hg h,magnetic_scalar_BPS hg h,
    magnetic_scalar_BPS hg ⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩,
    magnetic_scalar_BPS hg ⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩,
    W_X_zero h,(magnetic_twist hg h).1⟩

#print axioms full_bps_horizon
end AdS4CFT3.MABJM.Magnetic
