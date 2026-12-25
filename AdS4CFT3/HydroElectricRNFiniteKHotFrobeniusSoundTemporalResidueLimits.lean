import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusTemporalDensityResidue
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundResidue
/-!
# Physical temporal-source acoustic residue at small real momentum
The invariant polar sound residue scales as ε^−3.
The genuine h_tt/a_t source invariants contribute K=ε²,
and the trace matrix contributes another K in every physical
density entry (after the exact root product c₊c₋=−4aK).
Consequently the actual ordinary-source sound residues are
order ε. The complete leading coefficient matrix is derived
from the verified exact scalar sound residue limit.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotShearHydro
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def soundTemporalResidue (a ν ε:ℝ) (ha:0≤a) (hot:a<3) (ell d:ℂ):Readout:=
  temporalColumns ((ε:ℂ)^2) (plusDensityResidue ((ε:ℂ)^2) (ν:ℂ)
    (rootP a (ε^2):ℂ) (rootM a (ε^2):ℂ)
    (-soundPoleResidue a (ε^2) ha hot (soundContinuedFrequency ε ell d)))

lemma sound_temporal_residue_scaled_exact {a ν ε:ℝ} (ha:0≤a) (hot:a<3) (ν0:ν≠0) (ε0:0<ε)
    (ell d:ℂ):
    let K:=ε^2
    let c:ℂ:=rootP a K
    let e:ℂ:=rootM a K
    let r:= -(ε:ℂ)^3*soundPoleResidue a K ha hot (soundContinuedFrequency ε ell d)
    let R:=soundTemporalResidue a ν ε ha hot ell d
    R.energyMetric/(ε:ℂ)= -c/(6*(c-e))*r∧
    R.energyElectric/(ε:ℂ)=4*(ν:ℂ)/(3*(c-e))*r∧
    R.densityMetric/(ε:ℂ)= -(a:ℂ)/(2*(ν:ℂ)*(c-e))*r∧
    R.densityElectric/(ε:ℂ)=4*(a:ℂ)/(c*(c-e))*r:=by
  dsimp only
  let K:=ε^2
  let c:ℂ:=rootP a K
  let e:ℂ:=rootM a K
  let R:=soundPoleResidue a K ha hot (soundContinuedFrequency ε ell d)
  have P:c*e= -4*(a:ℂ)*(ε:ℂ)^2:=by
    have E:rootP a K*rootM a K= -4*a*K:=root_product ha (sq_nonneg ε)
    dsimp [c,e,K] at *
    exact_mod_cast E
  have C:c≠0:=ofReal_ne_zero.mpr ((lt_of_lt_of_le (by unfold c0;linarith)
    (roots_order ha (sq_nonneg ε)).2.1).ne')
  have G:c-e≠0:=sub_ne_zero.mpr (by dsimp [c,e,K];exact_mod_cast (roots_order ha (sq_nonneg ε)).2.2.ne')
  have E:e= -4*(a:ℂ)*(ε:ℂ)^2/c:=(eq_div_iff C).2 (by rw [mul_comm];exact P)
  have n:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have h:(ε:ℂ)≠0:=ofReal_ne_zero.mpr ε0.ne'
  unfold soundTemporalResidue temporalColumns plusDensityResidue
  simp only
  change (-(ε:ℂ)^2*((ε:ℂ)^2*c/(6*(c-e))*(-R)))/(ε:ℂ)= -c/(6*(c-e))*(-(ε:ℂ)^3*R)∧
    ((ε:ℂ)^2*(4*(ε:ℂ)^2*(ν:ℂ)/(3*(c-e))*(-R)))/(ε:ℂ)=4*(ν:ℂ)/(3*(c-e))*(-(ε:ℂ)^3*R)∧
    (-(ε:ℂ)^2*(-(c*e)/(8*(ν:ℂ)*(c-e))*(-R)))/(ε:ℂ)= -(a:ℂ)/(2*(ν:ℂ)*(c-e))*(-(ε:ℂ)^3*R)∧
    ((ε:ℂ)^2*(-e/(c-e)*(-R)))/(ε:ℂ)=4*(a:ℂ)/(c*(c-e))*(-(ε:ℂ)^3*R)
  refine ⟨?_,?_,?_,?_⟩
  · field_simp [h,G] <;>ring
  · field_simp [h,G] <;>ring
  · rw [P]
    field_simp [h,G,n] <;>ring
  · field_simp [h,C,G]
    linear_combination (norm:=ring) R*P

theorem actual_sound_temporal_residue_limits {a ν:ℝ} (ha:0≤a) (hot:a<3) (ν0:ν≠0)
    {ell:ℂ} (L:ell^2= -1/2) {d:ℝ→ℂ} {c:ℂ} {r:ℝ}
    (B:∀ᶠ ε:ℝ in 𝓝[>] 0,d ε∈closedBall c r):
    let R:=fun ε:ℝ=>soundTemporalResidue a ν ε ha hot ell (d ε)
    Tendsto (fun ε=> (R ε).energyMetric/(ε:ℂ)) (𝓝[>] 0) (𝓝 (-(c0 a:ℂ)*ell/6))∧
    Tendsto (fun ε=> (R ε).energyElectric/(ε:ℂ)) (𝓝[>] 0) (𝓝 (4*(ν:ℂ)*ell/3))∧
    Tendsto (fun ε=> (R ε).densityMetric/(ε:ℂ)) (𝓝[>] 0) (𝓝 (-(a:ℂ)*ell/(2*(ν:ℂ))))∧
    Tendsto (fun ε=> (R ε).densityElectric/(ε:ℂ)) (𝓝[>] 0) (𝓝 (4*(a:ℂ)*ell/(c0 a:ℂ))):=by
  dsimp only
  let l:=𝓝[>] (0:ℝ)
  let K:=fun ε:ℝ=>ε^2
  let p:=fun ε=>(rootP a (K ε):ℂ)
  let q:=fun ε=>(rootM a (K ε):ℂ)
  let v:=fun ε:ℝ=> -(ε:ℂ)^3*soundPoleResidue a (K ε) ha hot (soundContinuedFrequency ε ell (d ε))
  have V:Tendsto v l (𝓝 ((c0 a:ℂ)*ell)):=by
    simpa only [v,K,neg_mul,neg_neg] using (actual_sound_residue_normalization ha hot L B).neg
  have E:Tendsto (fun ε:ℝ=>ε) l (𝓝 0):=nhdsWithin_le_nhds
  have Kt:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using E.pow 2
  have Pt:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    simpa only [p,Function.comp_def,rootP_zero ha] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp Kt)
  have Qt:Tendsto q l (𝓝 0):=by
    simpa only [q,Function.comp_def,rootM_zero ha,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (rootM a 0)).comp (((rootM_cont a).tendsto 0).comp Kt)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have G:Tendsto (fun ε=>p ε-q ε) l (𝓝 (c0 a:ℂ)):=by simpa only [sub_zero] using Pt.sub Qt
  have A:= (Pt.neg.div (G.const_mul (6:ℂ)) (mul_ne_zero (by norm_num) cn)).mul V
  have B0:=((tendsto_const_nhds (x:=4*(ν:ℂ))).div (G.const_mul (3:ℂ)) (mul_ne_zero (by norm_num) cn)).mul V
  have C:=((tendsto_const_nhds (x:= -(a:ℂ))).div (G.const_mul (2*(ν:ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) vn) cn)).mul V
  have D:=((tendsto_const_nhds (x:=4*(a:ℂ))).div (Pt.mul G) (mul_ne_zero cn cn)).mul V
  have AE:-(c0 a:ℂ)/(6*(c0 a:ℂ))*((c0 a:ℂ)*ell)= -(c0 a:ℂ)*ell/6:=by field_simp [cn]
  have BE:4*(ν:ℂ)/(3*(c0 a:ℂ))*((c0 a:ℂ)*ell)=4*(ν:ℂ)*ell/3:=by field_simp [cn] <;>ring
  have CE:-(a:ℂ)/(2*(ν:ℂ)*(c0 a:ℂ))*((c0 a:ℂ)*ell)= -(a:ℂ)*ell/(2*(ν:ℂ)):=by field_simp [cn,vn]
  have DE:4*(a:ℂ)/((c0 a:ℂ)*(c0 a:ℂ))*((c0 a:ℂ)*ell)=4*(a:ℂ)*ell/(c0 a:ℂ):=by field_simp [cn] <;>ring
  rw [AE] at A
  rw [BE] at B0
  rw [CE] at C
  rw [DE] at D
  refine ⟨A.congr' ?_,B0.congr' ?_,C.congr' ?_,D.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε I
    exact (sound_temporal_residue_scaled_exact ha hot ν0 I ell (d ε)).1.symm
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε I
    exact (sound_temporal_residue_scaled_exact ha hot ν0 I ell (d ε)).2.1.symm
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε I
    exact (sound_temporal_residue_scaled_exact ha hot ν0 I ell (d ε)).2.2.1.symm
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε I
    exact (sound_temporal_residue_scaled_exact ha hot ν0 I ell (d ε)).2.2.2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
