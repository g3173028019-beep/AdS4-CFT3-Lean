import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentThermoConstants
import AdS4CFT3.HydroElectricRNFiniteKHotPhotonStaticMoments
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Full longitudinal diffusion-scale Fourier line shape
At s=−irK, the genuine causal full longitudinal limiting
admittance is ell[2γ+η/(ell+D_inc)]. Its dissipative
charge part is η r²/(D_inc²+r²), whereas the compressional
background is entirely reactive on real frequencies.
The exact imaginary response retains both contributions.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

def fullDiffusiveAdmittance (a:ℝ) (ell:ℂ):ℂ:=
  ell*(2*(gamma a:ℂ)+opticalIncoherentResidue a/(ell+(incoherentD a:ℂ)))

theorem full_diffusive_fourier_parts (a r:ℝ):
    (fullDiffusiveAdmittance a (realAxis r)).re=
      (1-gamma a)^2*r^2/(incoherentD a^2+r^2)∧
    (fullDiffusiveAdmittance a (realAxis r)).im=
      -2*gamma a*r-(1-gamma a)^2*incoherentD a*r/(incoherentD a^2+r^2):=by
  have E:opticalIncoherentResidue a=(((1-gamma a)^2:ℝ):ℂ):=by
    unfold opticalIncoherentResidue
    push_cast <;>rfl
  unfold fullDiffusiveAdmittance
  rw [E]
  generalize hη:(1-gamma a)^2=η
  constructor <;> simp [realAxis,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.normSq_apply] <;> ring

lemma full_diffusive_dissipation_nonnegative (a r:ℝ):
    0≤(fullDiffusiveAdmittance a (realAxis r)).re:=by
  rw [(full_diffusive_fourier_parts a r).1]
  positivity

lemma full_diffusive_dissipation_positive {a r:ℝ} (ha:0<a) (hot:a<3) (r0:r≠0):
    0<(fullDiffusiveAdmittance a (realAxis r)).re:=by
  rw [(full_diffusive_fourier_parts a r).1]
  have H:0<1-gamma a:=sub_pos.mpr (hot_gamma_range ha hot).2
  have D:=incoherentD_pos ha hot
  exact div_pos (mul_pos (sq_pos_of_pos H) (sq_pos_of_ne_zero r0)) (by positivity)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
