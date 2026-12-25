import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitsCore
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScaleCore
/-!
# Positive-root regular sound background on the diffusive scale
On s/K→ell≠0, the exact positive branch Darboux source
has limit −ell/[2(ell+D_shear)] after division by K,
while its numerator times K tends c₀ ell/(ell+D_shear).
The shared shear propagator cancels, giving the finite
scaled longitudinal background K²P₊→−2c₀, distinct from
the negative branch's actual charge diffusion pole.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux

lemma diffusive_plus_candidate {c ell D:ℂ} (C:c≠0) (E:ell+D≠0) (L:ell≠0)
    (H:c*D=1):
    (1/(ell+D)/(2*c)-1/2)≠0∧
    (c-1/(ell+D))/(1/(ell+D)/(2*c)-1/2)= -2*c:=by
  have A:1/(ell+D)/(2*c)-1/2= -ell/(2*(ell+D)):=by
    field_simp [C,E]
    linear_combination (norm:=ring) -H
  have B:c-1/(ell+D)=c*ell/(ell+D):=by
    field_simp [E]
    linear_combination (norm:=ring) H
  rw [A,B]
  have N: -ell/(2*(ell+D))≠0:=div_ne_zero (neg_ne_zero.mpr L) (mul_ne_zero (by norm_num) E)
  refine ⟨N,?_⟩
  apply (div_eq_iff N).mpr
  field_simp [E] <;>ring

lemma diffusive_plus_scaled_eq {K p g s P:ℂ} (k0:K≠0) (p0:p≠0)
    (H:(K^2/(2*p)*g-K/2-s^2)*P=K^2/(2*p)+p/K-g):
    (K*g/(2*p)-1/2-s^2/K)*(K^2*P)=K^3/(2*p)+p-K*g:=by
  field_simp [k0,p0] at H ⊢
  linear_combination (norm:=ring) H

theorem diffusive_plus_limit {ι:Type*} {l:Filter ι}
    {c ell D:ℂ} (C:c≠0) (E:ell+D≠0) (L:ell≠0) (H:c*D=1)
    {K p g s P:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (PL:Tendsto p l (𝓝 c))
    (GLim:Tendsto (fun i=>K i*g i) l (𝓝 (1/(ell+D))))
    (SL:Tendsto (fun i=>s i^2/K i) l (𝓝 0))
    (EQ:∀ᶠ i in l,(K i*g i/(2*p i)-1/2-s i^2/K i)*(K i^2*P i)=K i^3/(2*p i)+p i-K i*g i):
    Tendsto (fun i=>K i^2*P i) l (𝓝 (-2*c)):=by
  have N:2*c≠0:=mul_ne_zero (by norm_num) C
  have B:Tendsto (fun i=>K i*g i/(2*p i)-1/2-s i^2/K i) l
      (𝓝 (1/(ell+D)/(2*c)-1/2)):=by
    have T:=((GLim.div (PL.const_mul 2) N).sub_const (1/2)).sub SL
    simpa only [sub_zero,Pi.div_apply] using T
  have A:Tendsto (fun i=>K i^3/(2*p i)+p i-K i*g i) l
      (𝓝 (c-1/(ell+D))):=by
    have T:=(((KL.pow 3).div (PL.const_mul 2) N).add PL).sub GLim
    simpa only [zero_pow (by norm_num:3≠0),zero_div,zero_add,Pi.div_apply] using T
  obtain ⟨F,G⟩:=diffusive_plus_candidate C E L H
  have T:=A.div B F
  rw [G] at T
  apply T.congr'
  filter_upwards [EQ,B.eventually_ne F] with i I J
  exact (div_eq_iff J).mpr (by rw [mul_comm];exact I.symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
