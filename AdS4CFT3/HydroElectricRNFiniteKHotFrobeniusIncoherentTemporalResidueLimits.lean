import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentTemporalResidueExact
/-!
# Actual incoherent pole physical density residue scales
The true negative-master residue tends to η. With ordinary
unit temporal sources, the density electric pole residue is
−ηK, mixed residues are order K², and energy response to
temporal metric is order K³. These differing scales follow
from the actual root product and exact UV trace map rather
than assigning a hydrodynamic susceptibility independently.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotPhotonHydro HomogeneousStatic HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_incoherent_temporal_residue_limits {a ν r:ℝ} (ha:0<a) (hot:a<3)
    (ν0:ν≠0) (r0:r < incoherentD a) {ell:ℝ→ℂ}
    (B:∀ᶠ K:ℝ in 𝓝[>] 0,ell K∈closedBall (incoherentQNMCenter a) r)
    (Z:∀ᶠ K:ℝ in 𝓝[>] 0,incoherentRobinSource a K ha.le hot (ell K*(K:ℂ))=0):
    let η:=opticalIncoherentResidue a
    let R:=fun K:ℝ=>incoherentTemporalResidue a ν K ha.le hot (ell K)
    Tendsto (fun K=> (R K).energyMetric/(K:ℂ)^3) (𝓝[>] 0) (𝓝 ((gamma a:ℂ)*η/(6*(c0 a:ℂ))))∧
    Tendsto (fun K=> (R K).energyElectric/(K:ℂ)^2) (𝓝[>] 0) (𝓝 (4*(ν:ℂ)*η/(3*(c0 a:ℂ))))∧
    Tendsto (fun K=> (R K).densityMetric/(K:ℂ)^2) (𝓝[>] 0) (𝓝 (-(a:ℂ)*η/(2*(ν:ℂ)*(c0 a:ℂ))))∧
    Tendsto (fun K=> (R K).densityElectric/(K:ℂ)) (𝓝[>] 0) (𝓝 (-η)):=by
  dsimp only
  let l:=𝓝[>] (0:ℝ)
  let p:=fun K:ℝ=>(rootP a K:ℂ)
  let q:=fun K:ℝ=>(rootM a K:ℂ)
  let v:=fun K:ℝ=> -incoherentPoleResidue a K ha.le hot (ell K*(K:ℂ))
  let η:=opticalIncoherentResidue a
  have V:Tendsto v l (𝓝 (-η)):=(actual_incoherent_residue_limit ha hot r0 B Z).neg
  have Kt:Tendsto (fun K:ℝ=>K) l (𝓝 0):=nhdsWithin_le_nhds
  have Pt:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    simpa only [p,Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp Kt)
  have Qt:Tendsto q l (𝓝 0):=by
    simpa only [q,Function.comp_def,rootM_zero ha.le,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (rootM a 0)).comp (((rootM_cont a).tendsto 0).comp Kt)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have G:Tendsto (fun K=>p K-q K) l (𝓝 (c0 a:ℂ)):=by simpa only [sub_zero] using Pt.sub Qt
  have QR:Tendsto (fun K=>q K/(K:ℂ)) l (𝓝 (-(gamma a:ℂ))):=by
    have T:Tendsto (fun K=> -4*(a:ℂ)/p K) l (𝓝 (-4*(a:ℂ)/(c0 a:ℂ))):=
      (tendsto_const_nhds (x:= -4*(a:ℂ))).div Pt cn
    have E: -4*(a:ℂ)/(c0 a:ℂ)= -(gamma a:ℂ):=by rw [gamma_eq_root];ring
    rw [E] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with K I
    change -4*(a:ℂ)/(rootP a K:ℂ)=(rootM a K:ℂ)/(K:ℂ)
    exact_mod_cast (minus_shift_ratio ha (show 0<K from I)).symm
  have A:= (QR.div (G.const_mul (6:ℂ)) (mul_ne_zero (by norm_num) cn)).mul V
  have B0:=((tendsto_const_nhds (x:= -4*(ν:ℂ))).div (G.const_mul (3:ℂ)) (mul_ne_zero (by norm_num) cn)).mul V
  have C:=((tendsto_const_nhds (x:=(a:ℂ))).div (G.const_mul (2*(ν:ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) vn) cn)).mul V
  have D:=(Pt.div G cn).mul V
  have AE:-(gamma a:ℂ)/(6*(c0 a:ℂ))*(-η)=(gamma a:ℂ)*η/(6*(c0 a:ℂ)):=by ring
  have BE: -4*(ν:ℂ)/(3*(c0 a:ℂ))*(-η)=4*(ν:ℂ)*η/(3*(c0 a:ℂ)):=by ring
  have CE:(a:ℂ)/(2*(ν:ℂ)*(c0 a:ℂ))*(-η)= -(a:ℂ)*η/(2*(ν:ℂ)*(c0 a:ℂ)):=by ring
  have DE:(c0 a:ℂ)/(c0 a:ℂ)*(-η)= -η:=by rw [div_self cn,one_mul]
  rw [AE] at A;rw [BE] at B0;rw [CE] at C;rw [DE] at D
  refine ⟨A.congr' ?_,B0.congr' ?_,C.congr' ?_,D.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with K I
    exact (incoherent_temporal_residue_scaled_exact ha hot ν0 I (ell K)).1.symm
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with K I
    exact (incoherent_temporal_residue_scaled_exact ha hot ν0 I (ell K)).2.1.symm
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with K I
    exact (incoherent_temporal_residue_scaled_exact ha hot ν0 I (ell K)).2.2.1.symm
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with K I
    exact (incoherent_temporal_residue_scaled_exact ha hot ν0 I (ell K)).2.2.2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
