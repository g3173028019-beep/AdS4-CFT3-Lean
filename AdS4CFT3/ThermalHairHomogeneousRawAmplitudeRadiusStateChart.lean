import AdS4CFT3.ThermalHairHomogeneousFreeQuotientHorizonChart
import AdS4CFT3.ThermalHairHomogeneousActualHorizonStateInverse

/-! # Raw BF amplitude/radius gives a nonsingular true extensive state chart

For real positive physical volume and Newton constant,
S=Vol R²/(4G) and α=R√R a are the actual area entropy and
raw-to-physical BF logarithmic coefficient. These coordinates
have an explicit smooth inverse on R>0: R=√(4GS/Vol),
a=α/(R√R). Thus for a nonzero free quotient amplitude,
the genuine extensive state map has a local differentiable
inverse even before imposing independent source-coordinate
invertibility. This is a physical state readout, not an
assumption about a branch Hessian or its spectrum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def rawAmplitudeRadiusStateChart (vol G:ℝ) (x:ℝ×ℝ):ℝ×ℝ:=
  (vol*x.2^2/(4*G),x.2*Real.sqrt x.2*x.1)

def rawAmplitudeRadiusStateInverse (vol G:ℝ) (y:ℝ×ℝ):ℝ×ℝ:=
  let R:=Real.sqrt (4*G*y.1/vol)
  (y.2/(R*Real.sqrt R),R)

theorem raw_amplitude_radius_state_inverse_left {vol G a R:ℝ}
    (vp:0<vol) (gp:0<G) (rp:0<R):
    rawAmplitudeRadiusStateInverse vol G (rawAmplitudeRadiusStateChart vol G (a,R))=(a,R):=by
  have h:4*G*(vol*R^2/(4*G))/vol=R^2:=by field_simp [vp.ne',gp.ne'] <;> ring
  have sq:Real.sqrt (4*G*(vol*R^2/(4*G))/vol)=R:=by rw [h,Real.sqrt_sq rp.le]
  apply Prod.ext
  · change R*Real.sqrt R*a/(Real.sqrt (4*G*(vol*R^2/(4*G))/vol)*
      Real.sqrt (Real.sqrt (4*G*(vol*R^2/(4*G))/vol)))=a
    rw [sq]
    field_simp [rp.ne',(Real.sqrt_pos.mpr rp).ne']
  · exact sq

theorem raw_amplitude_radius_state_inverse_right {vol G S α:ℝ}
    (vp:0<vol) (gp:0<G) (sp:0<S):
    rawAmplitudeRadiusStateChart vol G (rawAmplitudeRadiusStateInverse vol G (S,α))=(S,α):=by
  let R:=Real.sqrt (4*G*S/vol)
  have p:0<4*G*S/vol:=by positivity
  have rp:0<R:=Real.sqrt_pos.mpr p
  have Rs:R^2=4*G*S/vol:=Real.sq_sqrt p.le
  apply Prod.ext
  · change vol*R^2/(4*G)=S
    rw [Rs]
    field_simp [vp.ne',gp.ne'] <;> ring
  · change R*Real.sqrt R*(α/(R*Real.sqrt R))=α
    field_simp [rp.ne',(Real.sqrt_pos.mpr rp).ne']

theorem raw_amplitude_radius_state_inverse_C1 {vol G S α:ℝ}
    (vp:0<vol) (gp:0<G) (sp:0<S):
    ContDiffAt ℝ 1 (rawAmplitudeRadiusStateInverse vol G) (S,α):=by
  let R:=fun y:ℝ×ℝ=>Real.sqrt (4*G*y.1/vol)
  have p:0<4*G*S/vol:=by positivity
  have rp:0<R (S,α):=Real.sqrt_pos.mpr p
  have D:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>4*G*y.1/vol) (S,α):=by fun_prop
  have RC:ContDiffAt ℝ 1 R (S,α):=D.sqrt p.ne'
  have SC:ContDiffAt ℝ 1 (fun y=>Real.sqrt (R y)) (S,α):=RC.sqrt rp.ne'
  have E:ContDiffAt ℝ 1 (fun y=>R y*Real.sqrt (R y)) (S,α):=RC.mul SC
  have A:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>y.2/(R y*Real.sqrt (R y))) (S,α):=
    contDiffAt_snd.div E (mul_ne_zero rp.ne' (Real.sqrt_pos.mpr rp).ne')
  exact A.prodMk RC

theorem actual_raw_amplitude_radius_state_local_inverse {vol G:ℝ} {x:ℝ×ℝ}
    (vp:0<vol) (gp:0<G) (rp:0<x.2):
    let E:=rawAmplitudeRadiusStateChart vol G
    let g:=rawAmplitudeRadiusStateInverse vol G
    g (E x)=x∧ContDiffAt ℝ 1 g (E x)∧
      (∀ᶠ z in 𝓝 x,g (E z)=z)∧(∀ᶠ y in 𝓝 (E x),E (g y)=y):=by
  let E:=rawAmplitudeRadiusStateChart vol G
  let g:=rawAmplitudeRadiusStateInverse vol G
  have gx:g (E x)=x:=by
    rcases x with ⟨a,R⟩
    exact raw_amplitude_radius_state_inverse_left vp gp rp
  have sp:0<(E x).1:=div_pos (mul_pos vp (sq_pos_of_pos rp)) (mul_pos (by norm_num) gp)
  refine ⟨gx,?_,?_,?_⟩
  · exact raw_amplitude_radius_state_inverse_C1 vp gp sp
  · have near:∀ᶠ z in 𝓝 x,0<z.2:=continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds rp)
    filter_upwards [near] with z zp
    rcases z with ⟨a,R⟩
    exact raw_amplitude_radius_state_inverse_left vp gp zp
  · have near:∀ᶠ y in 𝓝 (E x),0<y.1:=continuous_fst.continuousAt.tendsto.eventually (Ioi_mem_nhds sp)
    filter_upwards [near] with y yp
    rcases y with ⟨S,α⟩
    exact raw_amplitude_radius_state_inverse_right vp gp yp

theorem actual_horizon_state_left_inverse_requires_nonzero_scalar_response
    (M:RealStaticStateResponse) {S g:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {p u:ℝ}
    (D:HasFDerivAt S (M.horizonStateJacobian p u) x)
    (G:DifferentiableAt ℝ g (S x)) (E:∀ᶠ z in 𝓝 x,g (S z)=z):
    M.αa≠0:=by
  have N:=realThermalJacobian_det_nonzero_of_differentiable_local_left_inverse D G E
  intro z
  apply N
  simp [z]

#print axioms actual_raw_amplitude_radius_state_local_inverse
#print axioms actual_horizon_state_left_inverse_requires_nonzero_scalar_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
