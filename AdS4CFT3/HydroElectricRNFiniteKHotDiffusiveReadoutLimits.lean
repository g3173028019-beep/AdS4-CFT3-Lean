import AdS4CFT3.HydroElectricRNFiniteKHotLongitudinalSoundReadoutCore
import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitsCore
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMatrixCore
/-!
# Complete low-frequency diffusive-scale longitudinal response matrix
The genuine positive-root scaled trace is X=−2c₀ whereas
the genuine negative-root scaled trace is Y, which need not
vanish. Reusing the exact signed EJL readout gives both
energy rows and the contact-subtracted charge metric row
as frequency-independent compressional terms, with the
charge-electric response Y−2γ. The latter retains the full
incoherent diffusion contribution.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open Longitudinal HomogeneousStatic

theorem diffusive_readout_limits {ι:Type*} {l:Filter ι} {a ν:ℝ} (ha:0<a) (ν0:ν≠0)
    {K:ι→ℝ} {P M:ι→ℂ} {Y0:ℂ}
    (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0))
    (Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0))
    (Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (X:Tendsto (fun i=>(K i:ℂ)^2*P i) l (𝓝 (-2*(c0 a:ℂ))))
    (Y:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 Y0)):
    let R:=fun i=>Longitudinal.response (a:ℂ) (K i:ℂ) (ν:ℂ)
      (rootP a (K i):ℂ) (rootM a (K i):ℂ) (P i) (M i)
    Tendsto (fun i=>(K i:ℂ)*(R i).energyMetric) l (𝓝 (-(c0 a:ℂ)/3))∧
    Tendsto (fun i=>(K i:ℂ)*(R i).energyElectric) l (𝓝 (-8*(ν:ℂ)/3))∧
    Tendsto (fun i=>(K i:ℂ)*((R i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ)))) l
      (𝓝 (-(a:ℂ)/(ν:ℂ)))∧
    Tendsto (fun i=>(K i:ℂ)*(R i).densityElectric) l (𝓝 (Y0-2*(gamma a:ℂ))):=by
  let p:=fun i=>(rootP a (K i):ℂ)
  let m:=fun i=>(rootM a (K i):ℂ)
  let d:=fun i=>(delta a (K i):ℂ)
  let k:=fun i=>(K i:ℂ)
  let x:=fun i=>k i^2*P i
  let y:=fun i=>k i*M i
  let R:=fun i=>Longitudinal.response (a:ℂ) (k i) (ν:ℂ) (p i) (m i) (P i) (M i)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have Kc:Tendsto k l (𝓝 0):=by
    simpa only [ofReal_zero,Function.comp_def,k] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have KY:Tendsto (fun i=>k i*y i) l (𝓝 0):=by simpa only [zero_mul] using Kc.mul Y
  have mK:Tendsto (fun i=>((rootM a (K i)/K i:ℝ):ℂ)) l (𝓝 (-(gamma a:ℂ))):=by
    rw [gamma_eq_root]
    have T:Tendsto (fun i=> -4*(a:ℂ)/p i) l (𝓝 (-(4*(a:ℂ)/(c0 a:ℂ)))):=by
      simpa only [p,Pi.div_def,neg_mul,neg_div] using (tendsto_const_nhds (x:= -4*(a:ℂ))).div Rp cn
    apply T.congr'
    filter_upwards [KP] with i I
    change -4*(a:ℂ)/(rootP a (K i):ℂ)=((rootM a (K i)/K i:ℝ):ℂ)
    exact_mod_cast (HotDarboux.minus_shift_ratio ha I).symm
  have D6:Tendsto (fun i=>6*d i) l (𝓝 (6*(c0 a:ℂ))):=Δ.const_mul _
  have D3:Tendsto (fun i=>3*d i) l (𝓝 (3*(c0 a:ℂ))):=Δ.const_mul _
  have D8:Tendsto (fun i=>8*(ν:ℂ)*d i) l (𝓝 (8*(ν:ℂ)*(c0 a:ℂ))):=Δ.const_mul _
  have n6:(6:ℂ)*(c0 a:ℂ)≠0:=mul_ne_zero (by norm_num) cn
  have n3:(3:ℂ)*(c0 a:ℂ)≠0:=mul_ne_zero (by norm_num) cn
  have n8:(8:ℂ)*(ν:ℂ)*(c0 a:ℂ)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) vn) cn
  refine ⟨?_,?_,?_,?_⟩
  · have T:=((Rp.mul X).sub (Rm.mul KY)).div D6 n6
    have H:((c0 a:ℂ)*(-2*(c0 a:ℂ))-0*0)/(6*(c0 a:ℂ))= -(c0 a:ℂ)/3:=by
      field_simp [cn] <;>ring
    rw [H] at T
    apply T.congr'
    filter_upwards [KP] with i I
    change (p i*x i-m i*(k i*y i))/(6*d i)=k i*(R i).energyMetric
    simpa only [p,m,k,x,y,d,R,mul_assoc] using (sound_scaled_readouts ha.le I ν0 (P i) (M i)).1.symm
  · have T:=((X.sub KY).const_mul (4*(ν:ℂ))).div D3 n3
    have H:4*(ν:ℂ)*(-2*(c0 a:ℂ)-0)/(3*(c0 a:ℂ))= -8*(ν:ℂ)/3:=by
      field_simp [cn] <;>ring
    rw [H] at T
    apply T.congr'
    filter_upwards [KP] with i I
    change 4*(ν:ℂ)*(x i-k i*y i)/(3*d i)=k i*(R i).energyElectric
    exact (sound_scaled_readouts ha.le I ν0 (P i) (M i)).2.1.symm
  · have T:=((KY.sub X).const_mul (-4*(a:ℂ))).div D8 n8
    have H: -4*(a:ℂ)*(0-(-2*(c0 a:ℂ)))/(8*(ν:ℂ)*(c0 a:ℂ))=
        -(a:ℂ)/(ν:ℂ):=by field_simp [cn,vn] <;>ring
    rw [H] at T
    apply T.congr'
    filter_upwards [KP] with i I
    change -4*(a:ℂ)*(k i*y i-x i)/(8*(ν:ℂ)*d i)=
      k i*((R i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*k i))
    exact (sound_scaled_readouts ha.le I ν0 (P i) (M i)).2.2.1.symm
  · have T:=((Rp.mul Y).sub (mK.mul X)).div Δ cn
    have H:((c0 a:ℂ)*Y0-(-(gamma a:ℂ))*(-2*(c0 a:ℂ)))/(c0 a:ℂ)=
        Y0-2*(gamma a:ℂ):=by field_simp [cn] <;>ring
    rw [H] at T
    apply T.congr'
    filter_upwards [KP] with i I
    change (p i*y i-((rootM a (K i)/K i:ℝ):ℂ)*x i)/d i=k i*(R i).densityElectric
    exact (sound_scaled_readouts ha.le I ν0 (P i) (M i)).2.2.2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
