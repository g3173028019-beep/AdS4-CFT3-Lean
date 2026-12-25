import AdS4CFT3.HydroElectricRNFiniteKHotDiffusivePlusCore
import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScale
/-!
# Genuine positive-root longitudinal background at the diffusion scale
The actual hot positive axial master has K G₊→1/(ell+D)
when s/K→ell. Feeding this into the exact true polar
partner equation gives K²P₊→−2c₀ for every nonzero causal
ell. Thus the positive branch contributes a finite
compressional background, not another incoherent diffusion
pole. The ell=0 static boundary requires its own proof.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux Polar

theorem actual_hot_positive_diffusive_background {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (Lc:ell∈closedRight) (L0:ell≠0):
    Tendsto (fun i=>(K i:ℂ)^2*trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i))
      l (𝓝 (-2*(c0 a:ℂ))) :=by
  let g:=fun i=>FiniteKStability.greenCurve a (K i) (rootP a (K i)) ha.le hot (s i)
  let p:=fun i=>(rootP a (K i):ℂ)
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have PL:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have GLim:Tendsto (fun i=>(K i:ℂ)*g i) l (𝓝 (1/(ell+(shearD a:ℂ)))):=
    actual_hot_shear_scaled_green ha.le hot KL SL (Eventually.of_forall Kpos) S R Lc
  have SQ:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 0):=by
    have T:=R.mul SL
    simp only [mul_zero] at T
    exact T.congr' (Eventually.of_forall (fun i=>by
      change s i/(K i:ℂ)*s i=s i^2/(K i:ℂ)
      ring))
  have C:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have D:(c0 a:ℂ)*(shearD a:ℂ)=1:=by
    unfold shearD
    push_cast
    field_simp [C]
  apply diffusive_plus_limit C (shear_scale_denom_nonzero ha.le Lc) L0 D KC PL GLim SQ
  filter_upwards [S] with i Si
  have k:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
  have pp:0<rootP a (K i):=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le (Kpos i).le).2.1
  have pn:p i≠0:=ofReal_ne_zero.mpr pp.ne'
  have T:=true_hot_plus_trace_identity ha hot (Kpos i) Si
  have B:(b (K i) (rootP a (K i)):ℂ)=(K i:ℂ)^2/(2*p i):=by
    unfold b p
    push_cast
    rfl
  change ((b (K i) (rootP a (K i)):ℂ)*g i-(K i:ℂ)/2-s i^2)*P i=
    (b (K i) (rootP a (K i)):ℂ)+((rootP a (K i)/K i:ℝ):ℂ)-g i at T
  rw [B] at T
  push_cast at T
  exact diffusive_plus_scaled_eq k pn T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
