import AdS4CFT3.HydroElectricRNFiniteKHotDyonicPotentialUV
import AdS4CFT3.HydroElectricRNFiniteKPolarPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKPolarStaticSign
import AdS4CFT3.HydroElectricRNFiniteKMixedPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKMixedStaticEnergy
import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticLabPotentialGraph
/-!
# Actual hot potential-source matrix has a nonzero determinant at every causal s

The canonical input traces are the actual two global Robin
and two global Dirichlet Green functions. Their positive
root weights give strict physical positive-real admittances
at nonzero causal s (including the real Fourier axis), and
strict real negative static density/magnetic coefficients
at s=0. Therefore the potential-coordinate source graph
is invertible throughout the whole closed causal domain,
without a division by frequency at zero.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def hotGYY (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):ℂ:=
  YY F.a F.K (plusResponse (K:=F.K) F.apos.le F.hot S) (minusResponse (K:=F.K) F.apos.le F.hot S)
def hotGYA (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):ℂ:=
  YA F.a F.K ((F.μ*F.q)*(2*F.μ)) (plusResponse (K:=F.K) F.apos.le F.hot S) (minusResponse (K:=F.K) F.apos.le F.hot S)
def hotGAA (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):ℂ:=
  AA F.a F.K (plusResponse (K:=F.K) F.apos.le F.hot S) (minusResponse (K:=F.K) F.apos.le F.hot S)

lemma hot_root_weight_pos (F:PhysicalFamily):
    0<weightP (rootP F.a F.K) (rootM F.a F.K)∧0<weightM (rootP F.a F.K) (rootM F.a F.K):=by
  obtain ⟨p,m⟩:=root_signs F.apos F.Kpos
  have d:0<rootP F.a F.K-rootM F.a F.K:=by linarith
  exact ⟨div_pos (neg_pos.mpr m) d,div_pos p d⟩
lemma hot_density_weights (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):
    (F.densities S).densityElectric=
      (weightP (rootP F.a F.K) (rootM F.a F.K):ℝ)*polarPlus F.apos.le F.hot F.Kpos S+
      (weightM (rootP F.a F.K) (rootM F.a F.K):ℝ)*polarMinus F.apos.le F.hot F.Kpos S:=by
  have d:(rootP F.a F.K:ℂ)-(rootM F.a F.K:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast (roots_order F.apos.le F.Kpos.le).2.2.ne')
  unfold PhysicalFamily.densities densityResponse AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response weightP weightM
  push_cast
  field_simp [d] <;>ring
lemma hot_axial_weights (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):
    hotGAA F S=(weightP (rootP F.a F.K) (rootM F.a F.K):ℝ)*plusResponse (K:=F.K) F.apos.le F.hot S+
      (weightM (rootP F.a F.K) (rootM F.a F.K):ℝ)*minusResponse (K:=F.K) F.apos.le F.hot S:=by
  have d:(rootP F.a F.K:ℂ)-(rootM F.a F.K:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast (roots_order F.apos.le F.Kpos.le).2.2.ne')
  unfold hotGAA AA weightP weightM delta at *
  push_cast
  field_simp [d] <;>ring

lemma hot_positive_real_open (F:PhysicalFamily) {s:ℂ} (S:0<s.re):
    0<(-s*(F.densities S.le).densityElectric).re∧0<(hotGAA F S.le/(-s)).re:=by
  have P:=Polar.positive_real_admittance F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).1 S
  have M:=Polar.positive_real_admittance F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).2 S
  obtain ⟨wp,wm⟩:=hot_root_weight_pos F
  have e:-s*(F.densities S.le).densityElectric=
      (weightP (rootP F.a F.K) (rootM F.a F.K):ℝ)*(s*Polar.response F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).1 S.le)+
      (weightM (rootP F.a F.K) (rootM F.a F.K):ℝ)*(s*Polar.response F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).2 S.le):=by
    rw [hot_density_weights F (show s∈closedRight from S.le)]
    unfold polarPlus polarMinus Polar.response
    ring
  refine ⟨?_,transverse_positive_real F.apos.le F.hot F.Kpos S⟩
  rw [e]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [Complex.mul_re] at P M
  exact add_pos (mul_pos wp P) (mul_pos wm M)

lemma hot_fourier_positive (F:PhysicalFamily) {w:ℝ} (w0:w≠0):
    let s:ℂ:= -I*(w:ℂ)
    let C:s∈closedRight:=by simp [s,closedRight,Complex.mul_re]
    0<(-s*(F.densities C).densityElectric).re∧0<(hotGAA F C/(-s)).re:=by
  let s:ℂ:= -I*(w:ℂ)
  let C:s∈closedRight:=by simp [s,closedRight,Complex.mul_re]
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  obtain ⟨wp,wm⟩:=hot_root_weight_pos F
  have P:=Polar.positive_absorption F.apos.le F.hot F.Kpos rp w0
  have M:=Polar.positive_absorption F.apos.le F.hot F.Kpos rm w0
  have AP:=AdS4CFT3.Planar.Hydro.FiniteKStability.positive_absorption F.apos.le F.hot F.Kpos rp w0
  have AM:=AdS4CFT3.Planar.Hydro.FiniteKStability.positive_absorption F.apos.le F.hot F.Kpos rm w0
  have p:0< -(polarPlus F.apos.le F.hot F.Kpos C).im/w:=by simpa [polarPlus,Polar.response,s] using P
  have m:0< -(polarMinus F.apos.le F.hot F.Kpos C).im/w:=by simpa [polarMinus,Polar.response,s] using M
  have p':0< -w*(polarPlus F.apos.le F.hot F.Kpos C).im:=by
    have h:=mul_pos (sq_pos_of_ne_zero w0) p
    field_simp [w0] at h ⊢
    nlinarith
  have m':0< -w*(polarMinus F.apos.le F.hot F.Kpos C).im:=by
    have h:=mul_pos (sq_pos_of_ne_zero w0) m
    field_simp [w0] at h ⊢
    nlinarith
  have ap:0<(plusResponse (K:=F.K) F.apos.le F.hot C).im/w:=by
    unfold plusResponse
    simpa [s,mul_comm] using AP
  have am:0<(minusResponse (K:=F.K) F.apos.le F.hot C).im/w:=by
    unfold minusResponse
    simpa [s,mul_comm] using AM
  change 0<(-s*(F.densities C).densityElectric).re∧0<(hotGAA F C/(-s)).re
  constructor
  · rw [hot_density_weights F C]
    have j:(-s).re=0:=by simp [s,Complex.mul_re]
    have j':(-s).im=w:=by simp [s,Complex.mul_im]
    rw [Complex.mul_re,j,j']
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_sub]
    nlinarith only [mul_pos wp p',mul_pos wm m']
  · have H:(hotGAA F C/(-s)).re=(hotGAA F C).im/w:=by
      have r: -s=I*(w:ℂ):=by unfold s;ring
      rw [r,Complex.div_re]
      simp [Complex.mul_re,Complex.mul_im,normSq_apply]
      field_simp [w0]
    rw [H,hot_axial_weights F C]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [add_div,mul_div_assoc,mul_div_assoc]
    exact add_pos (mul_pos wp ap) (mul_pos wm am)

theorem hot_nonzero_causal_positive (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    0<(-s*(F.densities S).densityElectric).re∧0<(hotGAA F S/(-s)).re:=by
  have R:0≤s.re:=S
  rcases R.lt_or_eq with h|h
  · exact hot_positive_real_open F h
  · obtain ⟨w,e⟩:∃w:ℝ,s= -I*(w:ℂ):=by
      refine ⟨-s.im,?_⟩
      apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,h.symm]
    have w0:w≠0:=by intro x;apply s0;rw [e,x];simp
    subst s
    exact hot_fourier_positive F w0

theorem hot_static_density_negative (F:PhysicalFamily):
    let S:(0:ℂ)∈closedRight:=by simp [closedRight]
    (F.densities S).densityElectric.re<0∧(F.densities S).densityElectric.im=0:=by
  let S:(0:ℂ)∈closedRight:=by simp [closedRight]
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  obtain ⟨wp,wm⟩:=hot_root_weight_pos F
  have p:=Polar.static_response_pos F.apos.le F.hot F.Kpos rp
  have m:=Polar.static_response_pos F.apos.le F.hot F.Kpos rm
  have P:=Polar.static_response_real F.apos.le F.hot F.Kpos rp
  have M:=Polar.static_response_real F.apos.le F.hot F.Kpos rm
  have p':(polarPlus F.apos.le F.hot F.Kpos S).re<0:=by simpa [polarPlus,Polar.response] using p
  have m':(polarMinus F.apos.le F.hot F.Kpos S).re<0:=by simpa [polarMinus,Polar.response] using m
  have P':(polarPlus F.apos.le F.hot F.Kpos S).im=0:=by simpa [polarPlus,Polar.response] using P
  have M':(polarMinus F.apos.le F.hot F.Kpos S).im=0:=by simpa [polarMinus,Polar.response] using M
  change (F.densities S).densityElectric.re<0∧(F.densities S).densityElectric.im=0
  rw [hot_density_weights]
  constructor
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact add_neg (mul_neg_of_pos_of_neg wp p') (mul_neg_of_pos_of_neg wm m')
  · simp [Complex.add_im,Complex.mul_im,P',M']

theorem hot_potential_den_nonzero (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) {c b:ℝ} (angle:c^2+b^2=1):
    labDen (F.densities S).densityElectric (hotGAA F S) c b≠0:=by
  by_cases h:s=0
  · subst s
    obtain ⟨p,pI⟩:=hot_static_density_negative F
    exact ext_static_labDen_nonzero p pI (transverse_static_negative F.apos.le F.hot F.Kpos)
      (transverse_static_real F.apos.le F.hot F.Kpos) angle
  · obtain ⟨p,q⟩:=hot_nonzero_causal_positive F S h
    have N:=ext_lab_den_nonzero p q angle
    have e:labDen (-s*(F.densities S).densityElectric) (hotGAA F S/(-s)) c b=
      labDen (F.densities S).densityElectric (hotGAA F S) c b:=by
      unfold labDen
      field_simp [h] <;>ring
    rw [e] at N
    exact N

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
