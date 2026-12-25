import AdS4CFT3.ThermalHairPolarDynamicRobinComplexFluxUV
import AdS4CFT3.ThermalHairPolarDynamicRobinRawUVDecay
import AdS4CFT3.ThermalHairPolarDynamicRobinOriginalCanonical
import AdS4CFT3.ThermalHairPolarDynamicOffaxisPencil

/-!
# Actual complex-frequency UV imaginary energy of a real Robin mode

A real symmetric canonical S-shift leaves the imaginary
Wronskian unchanged. The true unshifted scalar canonical
momentum differs from the BF weighted normal by exactly
the already estimated nonlinear/geometric error.
Consequently the strong physical real Robin trace
implies zero imaginary UV flux even for complex frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate Real
open scoped Topology

theorem imag_real_normal_shift (W S:ℂ) (a:ℝ):
    (conj W*(S+(a:ℂ)*W)).im=(conj W*S).im:=by
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im,Complex.conj_re]
  ring

theorem imaginary_weighted_robin_normal (W S N err:ℂ) (w a c theta:ℝ)
    (wn:w≠0) (readout:S/(w:ℂ)=(c:ℂ)*N+err):
    (conj W*(S+(a:ℂ)*W)).im=
      (conj ((w:ℂ)*W)*((c:ℂ)*(N-(theta:ℂ)*((w:ℂ)*W))+err)).im:=by
  rw [imag_real_normal_shift]
  have E:conj W*S=conj ((w:ℂ)*W)*(S/(w:ℂ)):=by
    rw [map_mul,Complex.conj_ofReal]
    field_simp [Complex.ofReal_ne_zero.mpr wn] <;> ring
  rw [E,readout]
  let Y:ℂ:=(w:ℂ)*W
  have h:(c:ℂ)*(N-(theta:ℂ)*Y)+err=(c:ℂ)*N+err+((-c*theta:ℝ):ℂ)*Y:=by
    push_cast;ring
  rw [h,imag_real_normal_shift]

theorem original_imaginary_scalar_robin_exact (q:Data) (r theta:ℝ) (z:ℂ) (u:Quad)
    (rp:0<r) (fp:0<q.F) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    imaginaryEnergy (originalRobinCanonical q r z u)=
      (conj u.grav*originalRobinGravMomentum q r z u).im+
      (conj (reducedBFValue r u)*((2*q.gamma*q.F:ℝ)*
        (rawBFNormal q r u-(theta:ℂ)*reducedBFValue r u)+scalarRobinNormalError q r z u)).im:=by
  obtain ⟨x,y,p,n⟩:=original_robin_canonical_momenta q r z u
  unfold imaginaryEnergy
  rw [x,y,p,n,Complex.add_im]
  let S:=scalarRobinReduced r q.d (originalS r q) (originalZ r q) (originalP r q)
    (originalB r q) q.gamma q.lam z u
  let a:ℝ:= -3*q.gamma*r*(r^2*q.F)
  have A: S-3*(q.gamma:ℂ)*(r:ℂ)*originalS r q*u.scalar=S+(a:ℂ)*u.scalar:=by
    unfold originalS a
    push_cast
    ring
  rw [A]
  have E:=imaginary_weighted_robin_normal u.scalar S (rawBFNormal q r u)
    (scalarRobinNormalError q r z u) (realBFWeight r) a (2*q.gamma*q.F) theta
    (realBFWeight_positive rp).ne' (scalar_Robin_scaled_readout r q z u rp fp tn h)
  rw [E]
  rfl

theorem complex_original_robin_error_pair_zero {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α β X0 C0 z:ℂ} (mp:0<μ) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (geom:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>conj (reducedBFValue r (u r))*
      scalarRobinNormalError (fromCoordinates g l (x r)) r z (u r)) atTop (𝓝 0):=by
  let Y:=fun r=>reducedBFValue r (u r)
  let E:=fun r=>scalarRobinNormalError (fromCoordinates g l (x r)) r z (u r)
  have tr:=reduced_BF_Robin_trace mp X area src
  have y:=BF_weighted_value_over_log mp tr
  have e:=physical_robin_normal_error_log_zero (z:=z) l2 mp X bg src normal geom area
  have j:=((Complex.continuous_conj.continuousAt.tendsto.comp y).mul e)
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  apply (show Tendsto (fun r=>conj (Y r/(Real.log (r/μ):ℂ))*((Real.log (r/μ):ℂ)*E r)) atTop (𝓝 0) by
    simpa only [Function.comp_apply,mul_zero] using j).congr'
  filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
  rw [map_div₀,Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr h]
  rfl

#print axioms original_imaginary_scalar_robin_exact
#print axioms complex_original_robin_error_pair_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
