import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMaxwellActual
/-!
# Actual transverse electric hydrodynamic conductivity and Fourier line shape

At vanishing metric drive the physical electric source is
−s A₀ in common RN units and the true canonical electric
readout is AA times A₀. The horizon-derived two-master
limit therefore gives K σ⊥→γ/(ell+D) at every nonzero
frequency ratio ell. On the physical Fourier axis
s=−i rK the real scaled conductivity has the actual
Lorentzian line shape γ D/(D²+r²).
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

def transverseHydroCurve (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  AA a K (greenCurve a K (rootP a K) ha hot s) (greenCurve a K (rootM a K) ha hot s)/(-s)

lemma conductivity_scaled_algebra (a K:ℝ) (ha:0≤a) (hot:a<3)
    (K0:0<K) (s:ℂ):
    (K:ℂ)*transverseHydroCurve a K ha hot s=
    -(AA a K (greenCurve a K (rootP a K) ha hot s)
      (greenCurve a K (rootM a K) ha hot s))/(s/(K:ℂ)):=by
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  unfold transverseHydroCurve
  by_cases h:s=0
  · simp [h]
  · field_simp [k0,h] <;>ring

theorem actual_hot_transverse_scaled_conductivity {ι:Type*} {l:Filter ι} {a μ:ℝ}
    (ha:0≤a) (hot:a<3) (ma:μ^2=a)
    {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)) (Lc:ell∈closedRight) (e0:ell≠0):
    Tendsto (fun i=>(K i:ℂ)*transverseHydroCurve a (K i) ha hot (s i)) l
      (𝓝 ((gamma a:ℂ)/(ell+(shearD a:ℂ)))):=by
  have A:=actual_hot_transverse_hydro_Maxwell ha hot KL SL KP S ratio Lc
  have T:=A.neg.div ratio e0
  have d:=shear_scale_denom_nonzero ha Lc
  have E:-(-(gamma a:ℂ)*ell/(ell+(shearD a:ℂ)))/ell=
      (gamma a:ℂ)/(ell+(shearD a:ℂ)):=by
    field_simp [e0,d] <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [KP] with i I
  change -(AA a (K i) (greenCurve a (K i) (rootP a (K i)) ha hot (s i))
      (greenCurve a (K i) (rootM a (K i)) ha hot (s i)))/(s i/(K i:ℂ))=
      (K i:ℂ)*transverseHydroCurve a (K i) ha hot (s i)
  exact (conductivity_scaled_algebra a (K i) ha hot I (s i)).symm

lemma Fourier_hydro_line_shape (a r:ℝ) (ha:0≤a):
    ((gamma a:ℂ)/(-(r:ℂ)*I+(shearD a:ℂ))).re=
      gamma a*shearD a/(shearD a^2+r^2):=by
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.normSq_apply] <;>ring

theorem actual_hot_transverse_Fourier_hydro_limit {a μ:ℝ} (ha:0<a) (hot:a<3) (ma:μ^2=a)
    {r:ℝ} (r0:r≠0):
    Tendsto (fun K:ℝ=>((K:ℂ)*transverseHydroCurve a K ha.le hot (realAxis (r*K))).re)
      (𝓝[>](0:ℝ)) (𝓝 (gamma a*shearD a/(shearD a^2+r^2))):=by
  let l:=𝓝[>](0:ℝ)
  have KL:Tendsto (fun K:ℝ=>K) l (𝓝 0):=nhdsWithin_le_nhds
  have SL:Tendsto (fun K:ℝ=>realAxis (r*K)) l (𝓝 0):=by
    have C:Continuous (fun K:ℝ=>realAxis (r*K)):=by unfold realAxis;fun_prop
    have C0:ContinuousAt (fun K:ℝ=>realAxis (r*K)) 0:=C.continuousAt
    simpa only [mul_zero,realAxis,ofReal_zero,neg_zero,zero_mul] using C0.tendsto.mono_left nhdsWithin_le_nhds
  have KP:∀ᶠ K in l,0<K:=self_mem_nhdsWithin
  have S:∀ᶠ K in l,realAxis (r*K)∈closedRight:=Eventually.of_forall (fun K=>realAxis_mem _)
  have R:Tendsto (fun K:ℝ=>realAxis (r*K)/(K:ℂ)) l (𝓝 (realAxis r)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [KP] with K K0
    change realAxis r=realAxis (r*K)/(K:ℂ)
    unfold realAxis
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne']
  have e0:realAxis r≠0:=mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr r0)) I_ne_zero
  have T:=actual_hot_transverse_scaled_conductivity ha.le hot ma KL SL KP S R (realAxis_mem r) e0
  have Q: Tendsto (fun K:ℝ=>((K:ℂ)*transverseHydroCurve a K ha.le hot (realAxis (r*K))).re) l
      (𝓝 (((gamma a:ℂ)/(realAxis r+(shearD a:ℂ))).re)):=
    (Complex.continuous_re.tendsto _).comp T
  rw [show ((gamma a:ℂ)/(realAxis r+(shearD a:ℂ))).re=gamma a*shearD a/(shearD a^2+r^2) from
    Fourier_hydro_line_shape a r ha.le] at Q
  exact Q

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
