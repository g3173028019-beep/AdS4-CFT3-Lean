import AdS4CFT3.HydroElectricRNFiniteKHotPhotonStaticMoments
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentThermoConstants
/-!
# Exact hot incoherent charge-diffusion coefficient

The true momentum and frequency Wronskian coefficients
factor the leading polar negative-root source denominator
into the algebraically special factor B−ell and the
physical diffusive factor ell+D_inc. Here
D_inc=1−γ/2=(3+a)/[3(1+a)] and B=c₀/(8a)>0.
The numerator has the matching factor ell−B. This file
proves the exact factorization with the actual static
moment coefficients, prior to taking the radial limit.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

lemma momentum_plus_root_shift {a:ℝ} (ha:0<a):
    opticalMomentumCoefficient a+(gamma a:ℂ)^2/(c0 a:ℂ)=(incoherentD a:ℂ):=by
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have C:(gamma a:ℂ)/4+1/(c0 a:ℂ)=1/3:=by
    rw [gamma_eq_c0]
    field_simp [c0nz]
    unfold c0
    push_cast
    ring
  unfold opticalMomentumCoefficient incoherentD
  push_cast
  linear_combination (norm:=ring) (gamma a:ℂ)^2*C

lemma special_incoherent_residue_relation {a:ℝ} (ha:0<a):
    (specialScale a:ℂ)*(1-opticalIncoherentResidue a)=(incoherentD a:ℂ):=by
  have E:=special_gamma_half ha
  unfold opticalIncoherentResidue incoherentD
  push_cast
  linear_combination (norm:=ring) (2-(gamma a:ℂ))*E

lemma incoherent_den_factor {a:ℝ} (ha:0<a) (ell:ℂ):
    (specialScale a:ℂ)*(opticalIncoherentResidue a*ell+opticalMomentumCoefficient a)+
      (gamma a:ℂ)/(2*(c0 a:ℂ))-ell^2=
      ((specialScale a:ℂ)-ell)*(ell+(incoherentD a:ℂ)):=by
  have E:=special_gamma_half ha
  have M:=momentum_plus_root_shift ha
  have D:=special_incoherent_residue_relation ha
  have H:(specialScale a:ℂ)*(gamma a:ℂ)^2/(c0 a:ℂ)=
    (gamma a:ℂ)/(2*(c0 a:ℂ)):=by
    linear_combination (norm:=ring) ((gamma a:ℂ)/(c0 a:ℂ))*E
  rw [←H]
  linear_combination (norm:=ring) (specialScale a:ℂ)*M-ell*D

lemma incoherent_num_factor {a:ℝ} (ha:0<a) (ell:ℂ):
    -(specialScale a:ℂ)+(gamma a:ℂ)^2/(c0 a:ℂ)+
      opticalIncoherentResidue a*ell+opticalMomentumCoefficient a=
      opticalIncoherentResidue a*(ell-(specialScale a:ℂ)):=by
  have D:=special_incoherent_residue_relation ha
  have M:=momentum_plus_root_shift ha
  linear_combination (norm:=ring) M-D

lemma incoherent_partner_quotient {a:ℝ} (ha:0<a) (hot:a<3) {ell:ℂ}
    (Lc:0≤ell.re) (sp:ell≠(specialScale a:ℂ)):
    (opticalIncoherentResidue a*(ell-(specialScale a:ℂ)))/
      (((specialScale a:ℂ)-ell)*(ell+(incoherentD a:ℂ)))=
        -opticalIncoherentResidue a/(ell+(incoherentD a:ℂ)):=by
  have D:=incoherent_den_nonzero ha hot Lc
  have N:(specialScale a:ℂ)-ell≠0:=sub_ne_zero.mpr (Ne.symm sp)
  field_simp [D,N] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
