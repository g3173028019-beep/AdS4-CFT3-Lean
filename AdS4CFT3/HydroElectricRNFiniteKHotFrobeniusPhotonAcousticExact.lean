import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentPartner
import AdS4CFT3.HydroElectricRNAcousticScaledSourceCore
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundAxialScale
/-! # Exact negative-master determinant on acoustic scale -/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HotDarboux Polar

def photonAcousticSource (a:ℝ) (ha:0≤a) (hot:a<3) (ell:ℂ) (ε:ℝ) (d:ℂ):ℂ:=
  incoherentRobinSource a (ε^2) ha hot (soundContinuedFrequency ε ell d)/(ε:ℂ)^2

lemma acoustic_negative_source_exact {a ε:ℝ} (ha:0<a) (hot:a<3) (ε0:0<ε)
    (ell d:ℂ):
    let K:=ε^2
    let s:=soundContinuedFrequency ε ell d
    let p:ℂ:=rootP a K
    let g:=photonContinuedG a K ha.le hot s
    photonAcousticSource a ha.le hot ell ε d=
      -(p/(8*(a:ℂ)))*g-1/2-(ell+d*(ε:ℂ))^2:=by
  dsimp only
  let K:=ε^2
  let s:=soundContinuedFrequency ε ell d
  let p:ℂ:=rootP a K
  let g:=photonContinuedG a K ha.le hot s
  have E:(b K (rootM a K):ℂ)/(K:ℂ)= -p/(8*(a:ℂ)):=by
    unfold p
    exact_mod_cast minus_b_ratio ha (sq_pos_of_pos ε0)
  have K0:(K:ℂ)≠0:=ofReal_ne_zero.mpr (sq_pos_of_pos ε0).ne'
  have B:(b K (rootM a K):ℂ)=(-p/(8*(a:ℂ)))*(K:ℂ):=(div_eq_iff K0).mp E
  have BE:(b K (rootM a K):ℂ)=(-p/(8*(a:ℂ)))*(ε:ℂ)^2:=by
    simpa only [K,ofReal_pow] using B
  change ((b K (rootM a K):ℂ)*g-(K:ℂ)/2-s^2)/(ε:ℂ)^2=_
  change ((b K (rootM a K):ℂ)*g-((ε^2:ℝ):ℂ)/2-(soundContinuedFrequency ε ell d)^2)/(ε:ℂ)^2=_
  rw [ofReal_pow]
  exact acoustic_scaled_source_algebra (ofReal_ne_zero.mpr ε0.ne') BE

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
