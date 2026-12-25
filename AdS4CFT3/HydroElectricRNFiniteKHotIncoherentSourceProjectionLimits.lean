import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentSourceProjection
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPolarDiffusion
/-!
# Actual diffusive source projection of the two longitudinal CFT densities

The chosen invariant source direction annihilates the
positive master at every finite K, so the actual limiting
charge/energy responses have only the genuine negative-root
incoherent diffusivity. This is a physical projected
response, not identification of the entire longitudinal
electric conductivity with one diffusion pole.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotShearHydro Polar HomogeneousStatic
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open Longitudinal

theorem actual_hot_incoherent_density_projection {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} (Kpos:∀i,0<K i)
    (KL:Tendsto K l (𝓝 0)) {ell:ℂ} (Lc:ell∈closedRight) (sp:ell≠(specialScale a:ℂ)) (h:ℂ):
    let s:=fun i=>ell*(K i:ℂ)
    let z:=fun i=>incoherentElectricSource a (K i) ν h
    let R:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
    Tendsto (fun i=>(R i).energy h (z i)) l
      (𝓝 (-(opticalIncoherentResidue a)*h/(6*(ell+(incoherentD a:ℂ)))))∧
    Tendsto (fun i=>(K i:ℂ)*((R i).charge h (z i)-
      (a:ℂ)/(2*(ν:ℂ)*(K i:ℂ))*h)) l
      (𝓝 ((c0 a:ℂ)*opticalIncoherentResidue a*h/(8*(ν:ℂ)*(ell+(incoherentD a:ℂ))))) :=by
  let s:=fun i=>ell*(K i:ℂ)
  let z:=fun i=>incoherentElectricSource a (K i) ν h
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)
  let M:=fun i=>trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)
  let R:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
  have T:Tendsto (fun i=>(K i:ℂ)*M i) l
    (𝓝 (-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ)))):=
    actual_hot_incoherent_fixed_diffusive_ray ha hot Kpos KL Lc sp
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have dne:=incoherent_den_nonzero ha hot Lc
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  constructor
  · have Q:=((T.mul_const h).div_const 6)
    have E:-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ))*h/6=
      -(opticalIncoherentResidue a)*h/(6*(ell+(incoherentD a:ℂ))):=by field_simp [dne] <;>ring
    rw [E] at Q
    apply Q.congr'
    exact Eventually.of_forall (fun i=>by
      have X:=(incoherent_projection_readout ha.le (Kpos i) ν0 (P i) (M i) h).1
      change (R i).energy h (z i)=(K i:ℂ)*M i*h/6 at X
      exact X.symm)
  · have Q:=(((Rp.neg.mul T).mul_const h).div_const (8*(ν:ℂ)))
    have E:-(c0 a:ℂ)*(-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ)))*h/(8*(ν:ℂ))=
      (c0 a:ℂ)*opticalIncoherentResidue a*h/(8*(ν:ℂ)*(ell+(incoherentD a:ℂ))):=by field_simp [dne,vn] <;>ring
    rw [E] at Q
    apply Q.congr'
    exact Eventually.of_forall (fun i=>by
      have X: (R i).charge h (z i)-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ))*h=
        -(rootP a (K i):ℂ)*M i*h/(8*(ν:ℂ)):=
        (incoherent_projection_readout ha.le (Kpos i) ν0 (P i) (M i) h).2
      change -(rootP a (K i):ℂ)*((K i:ℂ)*M i)*h/(8*(ν:ℂ))=
        (K i:ℂ)*((R i).charge h (z i)-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ))*h)
      rw [X]
      ring)

theorem actual_hot_incoherent_Fourier_trace {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (r:ℝ):
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (realAxis (r*K i))) l
      (𝓝 (-(opticalIncoherentResidue a)/(realAxis r+(incoherentD a:ℂ)))):=by
  have T:=actual_hot_incoherent_fixed_diffusive_ray ha hot Kpos KL (realAxis_mem r)
    (actual_hot_incoherent_Fourier_special_ne ha r)
  apply T.congr'
  exact Eventually.of_forall (fun i=>by
    have E:realAxis r*(K i:ℂ)=realAxis (r*K i):=by unfold realAxis;push_cast;ring
    change (K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (realAxis r*(K i:ℂ))=_
    rw [E]
    )

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
