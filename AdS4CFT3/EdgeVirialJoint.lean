import AdS4CFT3.EdgeVirialJointLaw
/-! # Joint rank and total-charge cumulant generator beyond the dilute Poisson limit
For S=Σ xᵢ/(2T), the theorem resums the original localized expectation
E[t^N e^{(1−r)S}] for all t≥0 and r>0, not just derivatives at t=r=1. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma rate_shift (k:ℕ)(m z t r:ℝ):
    Grand.intensity k m (z*t/r)=Grand.intensity k m z*t/r:=by unfold Grand.intensity;ring
lemma scale_top {r:ℝ}(hr:0<r):Tendsto (fun T:ℝ=>T/r) atTop atTop:=(tendsto_div_const_atTop_of_pos hr).2 tendsto_id
theorem joint_leading {k:ℕ}(hk:0<k)(m:ℝ){z t r:ℝ}(hz:0≤z)(ht:0≤t)(hr:0<r):
    let u:=Grand.intensity k m z
    Tendsto (joint k m z t r) atTop (𝓝 (exp (u*(t/r-1)))):=by
  let u:=Grand.intensity k m z
  have h1:=(Grand.grand_partition hk m (div_nonneg (mul_nonneg hz ht) hr.le)).comp (scale_top hr)
  have h:=h1.div (Grand.grand_partition hk m hz) (exp_pos _).ne'
  rw [rate_shift,←exp_sub] at h
  have he:u*t/r-u=u*(t/r-1):=by ring
  rw [show Grand.intensity k m z*t/r-Grand.intensity k m z=u*(t/r-1) from he] at h
  apply h.congr';filter_upwards [eventually_ge_atTop (1:ℝ),(scale_top hr).eventually (eventually_ge_atTop (1:ℝ))] with T hT hR
  exact (joint_shift hk m z t hr hT hR).symm
/-- The non-Poisson, genuinely joint finite-fugacity correction. -/
theorem joint_correction {k:ℕ}(hk:0<k)(m:ℝ){z t r:ℝ}(hz:0≤z)(ht:0≤t)(hr:0<r):
    let u:=Grand.intensity k m z
    Tendsto (fun T:ℝ=>T*(log (joint k m z t r T)-u*(t/r-1))) atTop
      (𝓝 ((k*length (LDP.a m))*u^2/2*(1-t^2/r))):=by
  let u:=Grand.intensity k m z
  let v:=Grand.intensity k m (z*t/r)
  let b:ℝ:=k*length (LDP.a m)
  have hpos:0≤z*t/r:=div_nonneg (mul_nonneg hz ht) hr.le
  have hnum:=(pressure_correction hk m hpos).comp (scale_top hr)
  have hN:Tendsto (fun T:ℝ=>T*(log (Grand.Xi k m (z*t/r) (T/r))-v)) atTop (𝓝 (r*(-(v^2/2)*b))):=by
    apply (hnum.const_mul r).congr;intro T
    change r*((T/r)*(log (Grand.Xi k m (z*t/r) (T/r))-v))=_
    field_simp
  have hD:=pressure_correction hk m hz
  have h:=hN.sub hD
  have vE:v=u*t/r:=rate_shift _ _ _ _ _
  have hlim:r*(-(v^2/2)*b)-(-(u^2/2)*b)=b*u^2/2*(1-t^2/r):=by rw [vE];field_simp;ring
  change Tendsto (fun T:ℝ=>T*(log (joint k m z t r T)-u*(t/r-1))) atTop (𝓝 (b*u^2/2*(1-t^2/r)))
  rw [←hlim];apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ),(scale_top hr).eventually (eventually_ge_atTop (1:ℝ))] with T hT hR
  rw [joint_shift hk m z t hr hT hR,log_div (Grand.Xi_pos hk m hpos hR).ne' (Grand.Xi_pos hk m hz hT).ne']
  change T*(log (Grand.Xi k m (z*t/r) (T/r))-v)-T*(log (Grand.Xi k m z T)-u)=_
  rw [vE];ring
end AdS4CFT3.MassGas.Edge.Virial
