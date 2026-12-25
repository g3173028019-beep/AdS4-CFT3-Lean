import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularPolarMomentum
/-!
# Actual longitudinal charge response reduces to homogeneous optics

After the exact metric Ward contact is subtracted, every
entry of the physical fixed-invariant-source longitudinal
matrix has a finite zero-momentum limit at fixed s≠0.
The longitudinal electric admittance −s times the density
coefficient is *the same* threshold optical conductivity
as the transverse channel. This follows from the true
radial Dirichlet/Robin limits and their exact Darboux map,
not from an independently asserted rotational Ward limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma ext_annular_longitudinal_scaled_entries {K:ℝ} (K0:0<K) (ν:ℝ) (ν0:ν≠0) (s:ℂ):
    let p:ℂ:=(rootP 3 K:ℂ)
    let m:ℂ:=(rootM 3 K:ℂ)
    let d:ℂ:=(delta 3 K:ℂ)
    let x:ℂ:=(K:ℂ)*plusPolarTrace K0 s
    let y:ℂ:=minusPolarTrace K0 s
    let R:=extAnnularR K0 ν s
    R.energyMetric=(p*x-(K:ℂ)*m*y)/(6*d)∧
    R.energyElectric=4*(ν:ℂ)*(x-(K:ℂ)*y)/(3*d)∧
    R.densityMetric-3/(2*(ν:ℂ)*(K:ℂ))= -12*((K:ℂ)*y-x)/(8*(ν:ℂ)*d)∧
    R.densityElectric=(p*y-((rootM 3 K/K:ℝ):ℂ)*x)/d:=by
  have prod:(rootP 3 K:ℂ)*(rootM 3 K:ℂ)= -12*(K:ℂ):=by
    exact_mod_cast root_product (by norm_num:0≤(3:ℝ)) K0.le
  have kn:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have dn:(delta 3 K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos (by norm_num:0≤(3:ℝ)) K0.le).ne'
  have eq:(delta 3 K:ℂ)=(rootP 3 K:ℂ)-(rootM 3 K:ℂ):=by unfold delta;push_cast;rfl
  dsimp only
  unfold extAnnularR FluidGravity.DyonicEquilibrium.Longitudinal.response
  simp only
  dsimp only [plusPolarTrace,minusPolarTrace]
  rw [←eq,prod]
  push_cast
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · field_simp [kn,dn] <;>ring

theorem actual_extremal_longitudinal_small_momentum {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (ν:ℝ) (ν0:ν≠0)
    {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun i=>(extAnnularR (Kpos i) ν s).energyMetric) l (𝓝 (-2/s^2))∧
    Tendsto (fun i=>(extAnnularR (Kpos i) ν s).energyElectric) l (𝓝 (-4*(ν:ℂ)/(3*s^2)))∧
    Tendsto (fun i=>(extAnnularR (Kpos i) ν s).densityMetric-3/(2*(ν:ℂ)*(K i:ℂ))) l (𝓝 (-3/(2*(ν:ℂ)*s^2)))∧
    Tendsto (fun i=>(extAnnularR (Kpos i) ν s).densityElectric) l (𝓝 (thresholdOpticalGreen s/s^2)):=by
  have s0:s≠0:=by simpa using S.2
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  let p:=fun i=>(rootP 3 (K i):ℂ)
  let m:=fun i=>(rootM 3 (K i):ℂ)
  let d:=fun i=>(delta 3 (K i):ℂ)
  let a:=fun i=>((rootM 3 (K i)/K i:ℝ):ℂ)
  let x:=fun i=>(K i:ℂ)*plusPolarTrace (Kpos i) s
  let y:=fun i=>minusPolarTrace (Kpos i) s
  have k:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp KL
  have P:=rootP_continuous_ext.continuousAt.tendsto.comp KL
  have M:=rootM_continuous_ext.continuousAt.tendsto.comp KL
  rw [rootP_zero_ext] at P
  rw [rootM_zero_ext] at M
  have PL:Tendsto p l (𝓝 12):=by
    simpa [p,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp P
  have ML:Tendsto m l (𝓝 0):=by
    simpa [m,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp M
  have DL:Tendsto d l (𝓝 12):=by simpa [d,p,m,delta] using PL.sub ML
  have AL:Tendsto a l (𝓝 (-1)):=by
    have T:Tendsto (fun i=> -(12:ℂ)/p i) l (𝓝 (-1)):=by
      simpa [Pi.div_def] using (tendsto_const_nhds (x:=-(12:ℂ))).div PL (by norm_num)
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      change -(12:ℂ)/(rootP 3 (K i):ℂ)=((rootM 3 (K i)/K i:ℝ):ℂ)
      exact_mod_cast (ext_root_minus_ratio (Kpos i)).symm)
  obtain ⟨X,Y⟩:=actual_extremal_polar_small_momentum Kpos KL S
  have XL:Tendsto x l (𝓝 (-12/s^2)):=X
  have YL:Tendsto y l (𝓝 ((1+thresholdOpticalGreen s)/s^2)):=Y
  refine ⟨?_,?_,?_,?_⟩
  · have T:=((PL.mul XL).sub ((k.mul ML).mul YL)).div (DL.const_mul 6) (show 6*(12:ℂ)≠0 by norm_num)
    have eq:((12:ℂ)*(-12/s^2)-0*0*((1+thresholdOpticalGreen s)/s^2))/(6*12)= -2/s^2:=by field_simp [s0];ring
    rw [eq] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>(ext_annular_longitudinal_scaled_entries (Kpos i) ν ν0 s).1.symm)
  · have T:=((XL.sub (k.mul YL)).const_mul (4*(ν:ℂ))).div (DL.const_mul 3) (show 3*(12:ℂ)≠0 by norm_num)
    have eq:(4*(ν:ℂ)*(-12/s^2-0*((1+thresholdOpticalGreen s)/s^2)))/(3*12)= -4*(ν:ℂ)/(3*s^2):=by field_simp [s0];ring
    rw [eq] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>(ext_annular_longitudinal_scaled_entries (Kpos i) ν ν0 s).2.1.symm)
  · have T:=(((k.mul YL).sub XL).const_mul (-12:ℂ)).div (DL.const_mul (8*(ν:ℂ))) (mul_ne_zero (mul_ne_zero (by norm_num) vn) (by norm_num))
    have eq:((-12:ℂ)*(0*((1+thresholdOpticalGreen s)/s^2)-(-12/s^2)))/(8*(ν:ℂ)*12)= -3/(2*(ν:ℂ)*s^2):=by field_simp [s0,vn];ring
    rw [eq] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>(ext_annular_longitudinal_scaled_entries (Kpos i) ν ν0 s).2.2.1.symm)
  · have T:=((PL.mul YL).sub (AL.mul XL)).div DL (show (12:ℂ)≠0 by norm_num)
    have eq:((12:ℂ)*((1+thresholdOpticalGreen s)/s^2)-(-1)*(-12/s^2))/12=thresholdOpticalGreen s/s^2:=by field_simp [s0];ring
    rw [eq] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>(ext_annular_longitudinal_scaled_entries (Kpos i) ν ν0 s).2.2.2.symm)

theorem actual_extremal_longitudinal_optical_limit {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (ν:ℝ) (ν0:ν≠0)
    {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun i=> -s*(extAnnularR (Kpos i) ν s).densityElectric) l (𝓝 (thresholdOpticalSigma s)):=by
  have s0:s≠0:=by simpa using S.2
  have T:=((actual_extremal_longitudinal_small_momentum Kpos KL ν ν0 S).2.2.2).const_mul (-s)
  have E: -s*(thresholdOpticalGreen s/s^2)=thresholdOpticalSigma s:=by unfold thresholdOpticalSigma;field_simp [s0] <;>ring
  rwa [E] at T

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
