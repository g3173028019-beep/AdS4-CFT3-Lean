import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentDiffusionCoefficients
/-!
# Exact scaled negative-root polar ratio and diffusive limit arithmetic

The true momentum-corrected axial photon jet appears in
two scaled partner factors. In terms of p=positive root,
q=(p−c₀)/K, j=(G₋+γ)/K and r=s/K, the negative-root
numerator and denominator reduce to the functions below.
Their limiting common algebraic-special factor cancels,
leaving the actual incoherent diffusion propagator.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

def incoherentScaledNum (a:ℝ) (p q j:ℂ):ℂ:=
  -p/(8*(a:ℂ))+(gamma a:ℂ)*q/p-j
def incoherentScaledDen (a:ℝ) (p q j r:ℂ):ℂ:=
  -p/(8*(a:ℂ))*j+q/(2*(c0 a:ℂ))-r^2

lemma incoherent_scaled_num_at_limit {a:ℝ} (ha:0<a) (ell:ℂ):
    incoherentScaledNum a (c0 a:ℂ) (gamma a:ℂ)
      (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a)=
      opticalIncoherentResidue a*(ell-(specialScale a:ℂ)):=by
  unfold incoherentScaledNum
  have H:-(c0 a:ℂ)/(8*(a:ℂ))= -(specialScale a:ℂ):=by unfold specialScale;push_cast;ring
  rw [H]
  have E:=incoherent_num_factor ha ell
  linear_combination (norm:=ring) E

lemma incoherent_scaled_den_at_limit {a:ℝ} (ha:0<a) (ell:ℂ):
    incoherentScaledDen a (c0 a:ℂ) (gamma a:ℂ)
      (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a) ell=
      ((specialScale a:ℂ)-ell)*(ell+(incoherentD a:ℂ)):=by
  unfold incoherentScaledDen
  have H:-(c0 a:ℂ)/(8*(a:ℂ))= -(specialScale a:ℂ):=by unfold specialScale;push_cast;ring
  rw [H]
  have E:=incoherent_den_factor ha ell
  linear_combination (norm:=ring) E

theorem incoherent_scaled_ratio_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {p q j r U:ι→ℂ} {ell:ℂ}
    (Lc:0≤ell.re) (sp:ell≠(specialScale a:ℂ))
    (P:Tendsto p l (𝓝 (c0 a:ℂ)))
    (Q:Tendsto q l (𝓝 (gamma a:ℂ)))
    (J:Tendsto j l (𝓝 (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a)))
    (R:Tendsto r l (𝓝 ell))
    (E:∀ᶠ i in l,incoherentScaledDen a (p i) (q i) (j i) (r i)*U i=
      incoherentScaledNum a (p i) (q i) (j i)):
    Tendsto U l (𝓝 (-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ)))):=by
  have a0:(8:ℂ)*(a:ℂ)≠0:=mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ha.ne')
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have c2:(2:ℂ)*(c0 a:ℂ)≠0:=mul_ne_zero (by norm_num) c0nz
  have B:Tendsto (fun i=> -p i/(8*(a:ℂ))) l (𝓝 (-(c0 a:ℂ)/(8*(a:ℂ)))):=
    P.neg.div_const _
  have C:Tendsto (fun i=>(gamma a:ℂ)*q i/p i) l (𝓝 ((gamma a:ℂ)*(gamma a:ℂ)/(c0 a:ℂ))):=
    (Q.const_mul (gamma a:ℂ)).div P c0nz
  have N:Tendsto (fun i=>incoherentScaledNum a (p i) (q i) (j i)) l
    (𝓝 (incoherentScaledNum a (c0 a:ℂ) (gamma a:ℂ)
      (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a))):=
    (B.add C).sub J
  have D:Tendsto (fun i=>incoherentScaledDen a (p i) (q i) (j i) (r i)) l
    (𝓝 (incoherentScaledDen a (c0 a:ℂ) (gamma a:ℂ)
      (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a) ell)):=
    ((B.mul J).add (Q.div_const (2*(c0 a:ℂ)))).sub (R.pow 2)
  rw [incoherent_scaled_num_at_limit ha ell] at N
  rw [incoherent_scaled_den_at_limit ha ell] at D
  have dn:((specialScale a:ℂ)-ell)*(ell+(incoherentD a:ℂ))≠0:=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm sp)) (incoherent_den_nonzero ha hot Lc)
  have T:=N.div D dn
  rw [incoherent_partner_quotient ha hot Lc sp] at T
  apply T.congr'
  filter_upwards [E,D.eventually_ne dn] with i F d0
  change incoherentScaledNum a (p i) (q i) (j i)/incoherentScaledDen a (p i) (q i) (j i) (r i)=U i
  rw [←F,mul_div_cancel_left₀ _ d0]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
