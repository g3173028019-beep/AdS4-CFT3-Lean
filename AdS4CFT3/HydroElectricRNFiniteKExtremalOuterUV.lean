import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterWave
import AdS4CFT3.HydroElectricRNFiniteKExtremalDeformedEnergy
/-!
# Nondegenerate static extremal outer UV source

The true outer regular power solution on all u∈[0,1] has a
nonzero UV Dirichlet source at every real nonzero momentum.
Both endpoint fluxes for a hypothetical vanishing source are
derived from the selected field: at the UV the ordinary slope
is recovered, at the extremal horizon the power and canonical
momentum vanish. Strict deformed energy then forbids the mode.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter

def uY {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:=outerY (c:=c) h (1-u)
def uD {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:= -waveD (c:=c) h (1-u)
def uP {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:= -outerP (c:=c) h (1-u)

lemma actual_outer_wave {K c l:ℝ} (h:0≤l) (mass:V 3 K c 1=6*l*(l+1)):
    Wave 3 K c 0 (uY (c:=c) h) (uD (c:=c) h) (uP (c:=c) h):=by
  constructor
  · intro u U
    have X:=reverse_chart_open U
    have J:=outer_wave_ode h X mass
    have C:HasDerivAt (fun r:ℝ=>1-r) (-1) u:=((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    apply (J.1.scomp u C).congr_deriv
    simp [uD,Complex.real_smul]
  · intro u U
    have J:=outer_wave_ode h (reverse_chart_open U) mass
    unfold uP uD
    rw [J.2.1,show 1-(1-u)=u by ring]
    ring
  · intro u U
    have J:=outer_wave_ode h (reverse_chart_open U) mass
    have C:HasDerivAt (fun r:ℝ=>1-r) (-1) u:=((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    apply (J.2.2.scomp u C |>.neg).congr_deriv
    simp [uY,Complex.real_smul,show 1-(1-u)=u by ring]

lemma uY_continuous {c l:ℝ} (h:0≤l):
    ContinuousOn (uY (c:=c) h) (Icc 0 1):=by
  have A:Continuous (outerY (c:=c) h):=by
    unfold outerY field
    exact (Real.continuous_rpow_const h).ofReal.mul (solves_outer h).continuous
  exact (A.comp (continuous_const.sub continuous_id)).continuousOn

lemma outerD_continuous {c l:ℝ} (h:0≤l):
    ContinuousOn (outerD (c:=c) h) (Ioc 0 1):=by
  let A:=outer_patch (c:=c) h
  exact (A.inner_continuous (solves_outer (c:=c) h).continuous).continuousOn.div
    (A.phase.mul (Complex.continuous_ofReal.comp_continuousOn A.principal))
    (fun x X=>mul_ne_zero (A.nonzero x X) (ofReal_ne_zero.mpr (A.positive X).ne'))

lemma uD_continuous {c l:ℝ} (h:0≤l):
    ContinuousOn (uD (c:=c) h) (Ico 0 1):=by
  have A:ContinuousOn (fun x:ℝ=>((x^(l-1):ℝ):ℂ)) (Ioc 0 1):=by
    intro x X
    exact (Real.hasDerivAt_rpow_const (p:=l-1) (Or.inl X.1.ne')).ofReal_comp.continuousAt.continuousWithinAt
  have B:ContinuousOn (waveD (c:=c) h) (Ioc 0 1):=
    A.mul (((solves_outer (c:=c) h).continuous.continuousOn.const_mul (l:ℂ)).add
      (Complex.continuous_ofReal.continuousOn.mul (outerD_continuous h)))
  have M:MapsTo (fun u:ℝ=>1-u) (Ico 0 1) (Ioc 0 1):=fun u U=>⟨sub_pos.mpr U.2,sub_le_self _ U.1⟩
  exact (B.comp (continuous_const.sub continuous_id).continuousOn M).neg

lemma uv_slope_limit {K c l:ℝ} (h:0≤l) (mass:V 3 K c 1=6*l*(l+1))
    (src:uY (c:=c) h 0=0):
    Tendsto (fun u=>uY (c:=c) h u/(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
  have D0:Tendsto (uD (c:=c) h) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
    apply ((uD_continuous h) 0 (by norm_num)).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ico_self))
  have A:=actual_outer_wave h mass
  have d:Tendsto (deriv (uY (c:=c) h)) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
    apply D0.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (A.field u U).deriv.symm
  have b:HasDerivWithinAt (uY (c:=c) h) (uD (c:=c) h 0) (Ici 0) 0:=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun u U=>(A.field u U).differentiableAt.differentiableWithinAt)
      ((uY_continuous h 0 (by norm_num)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) d
  have q:= (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp (b.mono Ioi_subset_Ici_self)
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  simp [slope,src,Complex.real_smul,div_eq_mul_inv,mul_comm]

lemma uv_momentum_limit {K c l:ℝ} (h:0≤l) (mass:V 3 K c 1=6*l*(l+1)):
    Tendsto (uP (c:=c) h) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
  have D0:Tendsto (uD (c:=c) h) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
    apply ((uD_continuous h) 0 (by norm_num)).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ico_self))
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have T:=F.mul D0
  rw [one_mul] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  exact ((actual_outer_wave h mass).momentum u U).symm

lemma actual_uv_flux {K c l:ℝ} (h:0≤l) (mass:V 3 K c 1=6*l*(l+1))
    (src:uY (c:=c) h 0=0):
    Tendsto (zeroFlux 3 (uY (c:=c) h) (uP (c:=c) h)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have Y:=end_left (uY_continuous (c:=c) h)
  rw [src] at Y
  have P:=uv_momentum_limit h mass
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have Q:=P.sub (F.mul (uv_slope_limit h mass src))
  simp only [one_mul,sub_self] at Q
  have L:Tendsto (fun u=>uP (c:=c) h u-(d 3 u:ℂ)*uY (c:=c) h u)
    (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply Q.congr'
    filter_upwards with u
    unfold d;push_cast;ring
  change Tendsto (fun u=>dot (uY (c:=c) h u) (uP (c:=c) h u-(d 3 u:ℂ)*uY (c:=c) h u)) _ _
  simpa [dot] using dot_limit Y L

lemma actual_tip_flux {c l:ℝ} (h:0<l):
    Tendsto (zeroFlux 3 (uY (c:=c) h.le) (uP (c:=c) h.le)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have Y:= (outerY_tip (c:=c) h).comp distance_tip
  have P:= ((outerP_tip (c:=c) h.le).comp distance_tip).neg
  have d0:Tendsto (fun u:ℝ=>(d 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have p:HasDerivAt (d 3) (dd 3 1) 1:=dD (by norm_num)
    have e:(d 3 1:ℂ)=0:=by norm_num [d,f]
    simpa only [e] using p.ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[<](1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  change Tendsto (uY (c:=c) h.le) _ _ at Y
  have L:=P.sub (d0.mul Y)
  simp only [neg_zero,zero_mul,sub_zero] at L
  change Tendsto (fun u=>dot (uY (c:=c) h.le u) (uP (c:=c) h.le u-(d 3 u:ℂ)*uY (c:=c) h.le u)) _ _
  simpa [dot,uP,Function.comp_def] using dot_limit Y L

theorem outer_source_nonzero {K c l:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)):
    uY (c:=c) h.le 0≠0:=by
  intro src
  have A:=actual_outer_wave h.le mass
  have Z:=no_extreme_static_dirichlet K0 rt A (actual_uv_flux h.le mass src) (actual_tip_flux h)
  have t:=outer_tip_amplitude (c:=c) h.le
  have q:Tendsto (fun x:ℝ=>outerY (c:=c) h.le x/(x^l:ℝ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have z:=Z (1-x) (reverse_chart_open X)
    unfold uY at z
    rw [show 1-(1-x)=x by ring] at z
    rw [z,zero_div]
  exact one_ne_zero (tendsto_nhds_unique t q)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
