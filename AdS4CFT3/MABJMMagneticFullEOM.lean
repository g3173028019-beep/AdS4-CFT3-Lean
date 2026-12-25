import AdS4CFT3.MABJMMagneticScalarEOM
/-! Full scalar and Maxwell backreaction check independent of
supersymmetric integrability: the scalar-dependent magnetic energy
is varied off shell at fixed magnetic flux and fixed horizon size.
The exact derivatives cancel for all three vector scalars.
The radial hyper derivative also vanishes in its regular chart,
where X>0 and X<1, and the phase current is zero. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def scalarEOMNum (a b c:ℝ):ℝ:=
  ps a b c^2+(pR a b c-a)^2-(pR a b c-b)^2-(pR a b c-c)^2

theorem scaled_flux_at {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    HasDerivAt (fun s=>offshellMagneticNorm (xi a b c*(1+s)) (xi b c a) (xi c a b)
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b))
      (-rootProd a b c*scalarEOMNum a b c/(4*g^2*ps a b c^2)) 0:=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have r:=root_pos h
  have p:=pair_pos h
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have d:=scaled_magnetic_derivative (xi_pos h) (xi_pos h2) (xi_pos h3)
    (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  unfold scaledFluxDerivative at d
  have k2:=mag_K1_attractor h2
  have k3:=mag_K1_attractor h3
  rw [root_cycle a b c] at k2
  rw [root_cycle b c a,root_cycle a b c] at k3
  rw [mul_comm (xi c a b) (xi a b c)] at k2
  rw [xi_product h,mag_K1_attractor h,k2,k3] at d
  convert d using 1
  unfold scalarEOMNum m1 m0 nu pR
  rw [e2,e3]
  field_simp [hg.ne',r.ne',p.ne',h.1.ne',h.2.1.ne',h.2.2.1.ne']
  ring

def exactEffectivePotential (g h2 x y z X m0 m1 m2 m3:ℝ):ℝ:=
  g^2*magPotential x y z X+offshellMagneticNorm x y z m0 m1 m2 m3/(2*h2^2)

theorem real_scalar_EOM {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    HasDerivAt (fun s=>exactEffectivePotential g (horizonH2 g a b c)
      (xi a b c*(1+s)) (xi b c a) (xi c a b) (ps a b c)
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) 0 0:=by
  have d:=((scaled_potential_at h).const_mul (g^2)).fun_add
    ((scaled_flux_at hg h).div_const (2*(horizonH2 g a b c)^2))
  unfold exactEffectivePotential
  convert d using 1
  have r:=root_pos h
  have p:=pair_pos h
  have q:0<pR a b c:=by unfold pR;linarith [pair_le h]
  unfold scalarEOMNum at ⊢
  unfold horizonH2 pR
  field_simp [hg.ne',r.ne',p.ne',show 1-ps a b c≠0 from q.ne']
  ring

theorem hyper_scalar_EOM {g a b c:ℝ}(h:simplex a b c):
    HasDerivAt (fun X=>exactEffectivePotential g (horizonH2 g a b c)
      (xi a b c) (xi b c a) (xi c a b) X
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) 0 (ps a b c):=by
  unfold exactEffectivePotential
  convert ((hyper_potential_at h).const_mul (g^2)).add_const
    (offshellMagneticNorm (xi a b c) (xi b c a) (xi c a b) (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)/(2*(horizonH2 g a b c)^2)) using 1
  simp

theorem all_radial_scalars_EOM {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    HasDerivAt (fun s=>exactEffectivePotential g (horizonH2 g a b c)
      (xi a b c*(1+s)) (xi b c a) (xi c a b) (ps a b c)
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) 0 0 ∧
    HasDerivAt (fun s=>exactEffectivePotential g (horizonH2 g b c a)
      (xi b c a*(1+s)) (xi c a b) (xi a b c) (ps b c a)
      (m0 g) (m1 g b c a) (m1 g c a b) (m1 g a b c)) 0 0 ∧
    HasDerivAt (fun s=>exactEffectivePotential g (horizonH2 g c a b)
      (xi c a b*(1+s)) (xi a b c) (xi b c a) (ps c a b)
      (m0 g) (m1 g c a b) (m1 g a b c) (m1 g b c a)) 0 0 ∧
    HasDerivAt (fun X=>exactEffectivePotential g (horizonH2 g a b c)
      (xi a b c) (xi b c a) (xi c a b) X
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) 0 (ps a b c):=
  ⟨real_scalar_EOM hg h,real_scalar_EOM hg ⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩,
    real_scalar_EOM hg ⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩,hyper_scalar_EOM h⟩

#print axioms all_radial_scalars_EOM
end AdS4CFT3.MABJM.Magnetic
