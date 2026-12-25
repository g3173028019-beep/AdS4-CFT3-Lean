import AdS4CFT3.MABJMMagneticAxionEOM
/-! Glue the real-vector and axion EOM calculations into the
original full complex STU scalar potential and Maxwell kinetic
matrix. Along any real scalar displacement the effective energy
uses exactly the same complex theory as the imaginary displacement;
no different gauge model is substituted. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Complex Matrix Set Filter
open scoped BigOperators Topology

def fluxVector (m0 m1 m2 m3:ℝ):Fin 4→ℝ:=![m0,m1,m2,m3]

theorem period_real_offshell {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(i j:Fin 4):
    -(complexPeriod (diskFromXi x) (diskFromXi y) (diskFromXi z) i j).im=
    if i=j then (x*y*z)/(magSections x y z i)^2 else 0:=by
  rw [period_scaled hx hy hz,period_diagonal _ _
    (fun i=>by fin_cases i <;>simp [magSections,hx.ne',hy.ne',hz.ne']) (by positivity)]
  split_ifs <;>ring

theorem axMagNorm_real {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(a b c m0 m1 m2 m3:ℝ):
    axMagNorm (diskFromXi x) (diskFromXi y) (diskFromXi z) a b c (fluxVector m0 m1 m2 m3) 0=
      offshellMagneticNorm x y z m0 m1 m2 m3:=by
  unfold axMagNorm
  simp_rw [axLine_zero,period_real_offshell hx hy hz]
  simp [fluxVector,magSections,Fin.sum_univ_four,offshellMagneticNorm]
  field_simp [hx.ne',hy.ne',hz.ne']

def originalRealEnergy (g H x y z X m0 m1 m2 m3:ℝ):ℝ:=
  g^2*complexPotential (diskFromXi x) (diskFromXi y) (diskFromXi z) 0 0 0 X+
  axMagNorm (diskFromXi x) (diskFromXi y) (diskFromXi z) 0 0 0
    (fluxVector m0 m1 m2 m3) 0/(2*H^2)

theorem original_real_equals {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1)(g H m0 m1 m2 m3:ℝ):
    originalRealEnergy g H x y z X m0 m1 m2 m3=
      exactEffectivePotential g H x y z X m0 m1 m2 m3:=by
  unfold originalRealEnergy exactEffectivePotential
  rw [real_restriction,xi_real_potential hx hy hz hX,axMagNorm_real hx hy hz]

set_option maxHeartbeats 800000 in
theorem original_scaled_scalar {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    HasDerivAt (fun s=>originalRealEnergy g (horizonH2 g a b c)
      (xi a b c*(1+s)) (xi b c a) (xi c a b) (ps a b c)
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) 0 0:=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  let f:=fun s:ℝ=>originalRealEnergy g (horizonH2 g a b c)
    (xi a b c*(1+s)) (xi b c a) (xi c a b) (ps a b c) (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  let f0:=fun s:ℝ=>exactEffectivePotential g (horizonH2 g a b c)
    (xi a b c*(1+s)) (xi b c a) (xi c a b) (ps a b c) (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  have dh:HasDerivAt f0 0 0:=real_scalar_EOM hg h
  have eq:f=ᶠ[𝓝 0] f0:=by
    filter_upwards [Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num)] with s hs
    exact original_real_equals (mul_pos (xi_pos h) (by linarith [show -1<s from hs]))
      (xi_pos h2) (xi_pos h3) ((pair_le h).trans_lt (by norm_num)).ne g (horizonH2 g a b c) (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  exact dh.congr_of_eventuallyEq eq

set_option maxHeartbeats 800000 in
theorem original_hyper_scalar {g a b c:ℝ}(h:simplex a b c):
    HasDerivAt (fun X=>originalRealEnergy g (horizonH2 g a b c)
      (xi a b c) (xi b c a) (xi c a b) X
      (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) 0 (ps a b c):=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  let f:=fun X:ℝ=>originalRealEnergy g (horizonH2 g a b c)
    (xi a b c) (xi b c a) (xi c a b) X (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  let f0:=fun X:ℝ=>exactEffectivePotential g (horizonH2 g a b c)
    (xi a b c) (xi b c a) (xi c a b) X (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  have dh:HasDerivAt f0 0 (ps a b c):=hyper_scalar_EOM h
  have eq:f=ᶠ[𝓝 (ps a b c)] f0:=by
    filter_upwards [Iio_mem_nhds ((pair_le h).trans_lt (by norm_num: (1/3:ℝ)<1))] with X hX
    exact original_real_equals (xi_pos h) (xi_pos h2) (xi_pos h3) (ne_of_lt hX) g (horizonH2 g a b c) (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)
  exact dh.congr_of_eventuallyEq eq

theorem original_all_axions {g a b c:ℝ}(h:simplex a b c)(A B C:ℝ):
    HasDerivAt (fun s=>g^2*complexPotential (diskFromXi (xi a b c)) (diskFromXi (xi b c a)) (diskFromXi (xi c a b))
        (A*s) (B*s) (C*s) (ps a b c)+
      axMagNorm (diskFromXi (xi a b c)) (diskFromXi (xi b c a)) (diskFromXi (xi c a b))
        A B C (fluxVector (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b)) s/
        (2*(horizonH2 g a b c)^2)) 0 0:=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  exact all_axions_EOM (disk_real_domain (xi_pos h)) (disk_real_domain (xi_pos h2)) (disk_real_domain (xi_pos h3))
    ((pair_le h).trans_lt (by norm_num)).ne g (horizonH2 g a b c) A B C
    (fluxVector (m0 g) (m1 g a b c) (m1 g b c a) (m1 g c a b))

#print axioms original_scaled_scalar
#print axioms original_hyper_scalar
#print axioms original_all_axions
end AdS4CFT3.MABJM.Magnetic
