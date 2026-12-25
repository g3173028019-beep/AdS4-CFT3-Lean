import AdS4CFT3.ThermalHairPolarDynamicActualBFWeight

/-!
# Genuine BF mixed logarithmic source: imaginary normal energy

For nonzero logarithmic scalar source, the unrenormalized real
energy diverges logarithmically, but the imaginary canonical
energy retains a finite Robin form. The strong normal error
(log r)(N−α)→0 is essential. At real mixed coupling β=κ α,
this imaginary endpoint vanishes, without making α zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Real Filter Set
open scoped Topology

theorem strong_BF_normal_limit {log weight s:ℝ→ℂ} (L:BoundaryWeight log weight)
    {w:ℝ→Cell} {α β:ℂ} (H:BFPacket log weight s w α β):
    Tendsto (fieldN weight s w) atTop (𝓝 α):=by
  have A: Tendsto (fun r=>log r*(fieldN weight s w r-α)*(log r)⁻¹+α) atTop (𝓝 α):=by
    simpa only [fieldN,mul_zero,zero_mul,zero_add] using (H.normal.mul L.inverse).add_const α
  apply A.congr'
  filter_upwards [L.nonzero] with r rn
  field_simp [rn] <;> ring

theorem complex_BF_imaginary_pair_limit {log weight s:ℝ→ℂ} (L:BoundaryWeight log weight)
    (realLog:∀ᶠ r in atTop,conj (log r)=log r)
    {w:ℝ→Cell} {α β:ℂ} (H:BFPacket log weight s w α β):
    Tendsto (fun r=>(conj (fieldX weight w r)*fieldN weight s w r).im) atTop (𝓝 ((conj β*α).im)):=by
  let X:=fieldX weight w
  let N:=fieldN weight s w
  have R:Tendsto (fun r=>X r-log r*α) atTop (𝓝 β):=H.response
  have J:Tendsto (fun r=>conj (X r-log r*α)) atTop (𝓝 (conj β)):=
    Complex.continuous_conj.continuousAt.tendsto.comp R
  have A:Tendsto (fun r=>conj (X r/log r)) atTop (𝓝 (conj α)):=
    Complex.continuous_conj.continuousAt.tendsto.comp (H.scaled L.toScale)
  have T: Tendsto (fun r=>conj (X r-log r*α)*α+conj (X r/log r)*(log r*(N r-α)))
      atTop (𝓝 (conj β*α)):=by
    simpa only [N,fieldN,mul_zero,add_zero] using (J.mul_const α).add (A.mul H.normal)
  have I:= (Complex.continuous_im.tendsto (conj β*α)).comp T
  apply (show Tendsto (fun r=>(conj (X r-log r*α)*α+conj (X r/log r)*(log r*(N r-α))).im)
      atTop (𝓝 ((conj β*α).im)) from I).congr'
  filter_upwards [L.nonzero,realLog] with r rn real
  simp only [map_sub,map_mul,map_div₀,real]
  have E:(conj (X r)-log r*conj α)*α+conj (X r)/log r*(log r*(N r-α))=
      conj (X r)*N r-log r*(conj α*α):=by field_simp [rn] <;> ring
  rw [E,Complex.sub_im]
  have A0:(log r*(conj α*α)).im=0:=by
    have l0: (log r).im=0:=Complex.conj_eq_iff_im.mp real
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,l0,zero_mul,add_zero]
    ring
  rw [A0,sub_zero]

theorem BF_Robin_imaginary_pair_zero {log weight s:ℝ→ℂ} (L:BoundaryWeight log weight)
    (realLog:∀ᶠ r in atTop,conj (log r)=log r)
    {w:ℝ→Cell} {α β:ℂ} {κ:ℝ} (H:BFPacket log weight s w α β) (BC:β=(κ:ℂ)*α):
    Tendsto (fun r=>(conj (fieldX weight w r)*fieldN weight s w r).im) atTop (𝓝 0):=by
  have J:=complex_BF_imaginary_pair_limit L realLog H
  have e:(conj β*α).im=0:=by
    rw [BC,map_mul,Complex.conj_ofReal]
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,sub_zero,add_zero]
    ring
  rwa [e] at J

theorem actual_BF_log_real (μ:ℝ):
    ∀ᶠ r in atTop,conj (dynBFLog μ r)=dynBFLog μ r:=by
  filter_upwards with r
  exact Complex.conj_ofReal _

#print axioms complex_BF_imaginary_pair_limit
#print axioms BF_Robin_imaginary_pair_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
