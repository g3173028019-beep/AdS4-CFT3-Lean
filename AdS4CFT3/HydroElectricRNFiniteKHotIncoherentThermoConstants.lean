import AdS4CFT3.HydroElectricRNHomogeneousStaticPolynomial
import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
/-! The explicit hot RN thermodynamic constants entering the incoherent charge-diffusion denominator. -/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

lemma gamma_eq_c0 (a:ℝ):(gamma a:ℂ)=4*(a:ℂ)/(c0 a:ℂ):=by
  unfold gamma c0
  push_cast <;>rfl

def incoherentD (a:ℝ):ℝ:=1-gamma a/2
def specialScale (a:ℝ):ℝ:=c0 a/(8*a)

lemma hot_gamma_range {a:ℝ} (ha:0<a) (hot:a<3):0<gamma a∧gamma a<1:=by
  unfold gamma
  have q:0<3*(1+a):=by positivity
  exact ⟨div_pos (by positivity) q,(div_lt_iff₀ q).mpr (by linarith)⟩

lemma incoherentD_pos {a:ℝ} (ha:0<a) (hot:a<3):0 < incoherentD a:=by
  unfold incoherentD
  linarith [(hot_gamma_range ha hot).2]

lemma incoherentD_value {a:ℝ} (ha:0≤a):incoherentD a=(3+a)/c0 a:=by
  have C:c0 a≠0:=by unfold c0;linarith
  unfold incoherentD gamma
  change 1-(4*a/c0 a)/2=(3+a)/c0 a
  field_simp [C]
  unfold c0
  ring

lemma specialScale_pos {a:ℝ} (ha:0<a):0 < specialScale a:=by
  unfold specialScale c0
  positivity

lemma special_gamma_half {a:ℝ} (ha:0<a):
    (specialScale a:ℂ)*(gamma a:ℂ)=1/2:=by
  have a0:(a:ℂ)≠0:=ofReal_ne_zero.mpr ha.ne'
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  rw [gamma_eq_c0]
  unfold specialScale
  push_cast
  field_simp [a0,c0nz] <;>norm_num

lemma incoherent_den_nonzero {a:ℝ} (ha:0<a) (hot:a<3) {ell:ℂ} (Lc:0≤ell.re):
    ell+(incoherentD a:ℂ)≠0:=by
  intro z
  have E:=congrArg Complex.re z
  simp only [add_re,ofReal_re,zero_re] at E
  linarith [incoherentD_pos ha hot]


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
