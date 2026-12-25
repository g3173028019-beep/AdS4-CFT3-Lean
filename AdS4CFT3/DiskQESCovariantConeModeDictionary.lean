import AdS4CFT3.DiskQESCovariantConeSquaredPoleSpectrum
import AdS4CFT3.DiskQESCovariantCrossedExtremals
import AdS4CFT3.DiskQESAngularEndpointCurrent

/-!
# True finite-amplitude cone shape modes and the renormalized radial current

Evenness, periodic translation at the seam, and the actual transfer
function identify the convolution of every sine/cosine pair with the
regular Jacobi branch. The cutoff current has a local pole −n²/t.
After its removal the finite nonlocal symbol is n(n²−1), including
the conformal zero channels n=0,1; it is not the totalized value at t=0.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel.Spectrum
open AdS4CFT3.DiskQES.Covariant Harmonic Renyi.Disk

theorem centered_data {b : ℝ→ℝ} (P : Function.Periodic b (2*π)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    extension b t φ=meanRim (fun θ=>bulk t θ*b (φ+θ)) := by
  obtain ⟨Q,E⟩:=covers_depth (show t∈Ioc (0:ℝ) 1 from ⟨T.1,T.2.le⟩)
  rw [←E,seam_translation Q P]; unfold extend meanRim; simp_rw [metric_kernel Q]

theorem sine_channel (t n : ℝ) :
    meanRim (fun θ=>bulk t θ*sin (n*θ))=0 := by
  let f:=fun θ=>bulk t θ*sin (n*θ)
  have N : ∀θ,f (-θ)= -f θ := by intro θ; simp [f,bulk,denom,mul_neg,sin_neg]
  have E:=intervalIntegral.integral_comp_neg (a:= -π) (b:=π) (f:=f)
  simp only [N,neg_neg,intervalIntegral.integral_neg] at E
  change (∫θ in -π..π,f θ)/(2*π)=0
  rw [show (∫θ in -π..π,f θ)=0 by linarith only [E],zero_div]

theorem wave_translation (n c s φ θ : ℝ) :
    wave n c s (φ+θ)=wave n c s φ*cos (n*θ)+(s*cos (n*φ)-c*sin (n*φ))*sin (n*θ) := by
  unfold wave; rw [mul_add,cos_add,sin_add]; ring

theorem physical_wave {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) (c s φ : ℝ) :
    extension (wave n c s) t φ=U n t*wave n c s φ := by
  rw [centered_data (fun θ=>periodic (n:=n) c s θ) T]
  let f:=fun θ=>bulk t θ*probe n θ
  let g:=fun θ=>bulk t θ*sin ((n:ℝ)*θ)
  let q:=s*cos ((n:ℝ)*φ)-c*sin ((n:ℝ)*φ)
  have B:=bulk_cont T; have S : Continuous (fun θ=>sin ((n:ℝ)*θ)) := by fun_prop
  have J (θ:ℝ) : bulk t θ*wave n c s (φ+θ)=wave n c s φ*f θ+q*g θ := by
    rw [wave_translation]; unfold f g q probe; ring
  have E:=congrArg meanRim (funext J)
  rw [mean_linear (f:=f) (g:=g) (B.mul (probe_cont n)) (B.mul S)] at E
  change _=wave n c s φ*moment (bulk t) n+q*meanRim (fun θ=>bulk t θ*sin ((n:ℝ)*θ)) at E
  rw [transfer_is_regular_mode T,sine_channel,mul_zero,add_zero,mul_comm] at E; exact E

theorem physical_constant {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (b φ : ℝ) : extension (fun _=>b) t φ=b := by
  rw [centered_data (fun _=>rfl) T]
  have E:=mean_scale (bulk t) b; rw [bulk_mass T,mul_one] at E
  simpa only [mul_comm] using E

theorem physical_mode {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) (b c s φ : ℝ) :
    extension (fun y=>b+wave n c s y) t φ=modeCut n b c s t φ := by
  rw [extension_additive (b:=fun _=>b) (c:=wave n c s) continuous_const (wave_cont ..) T φ,physical_constant T,physical_wave T]; rfl

theorem mode_radial_current {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) (b c s φ : ℝ) :
    radialCurrent (extension (fun y=>b+wave n c s y)) φ t=J n t*wave n c s φ := by
  have E : (fun x=>extension (fun y=>b+wave n c s y) x φ)=ᶠ[𝓝 t] (fun x=>modeCut n b c s x φ) := by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using physical_mode X n b c s φ
  rw [←(actual_mode_currents T n b c s φ).1]
  unfold radialCurrent; rw [E.deriv_eq]

theorem current_finite_symbol (n : ℝ) :
    Tendsto (fun t=>J n t+n^2/t) (𝓝[>] 0) (𝓝 (n*(n^2-1))) := by
  have D:=Angular.scaled_current_deriv_at_zero n
  have Z : Angular.scaledJ n 0= -n^2 := by simp [Angular.scaledJ,B,ratio]; ring
  apply D.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  simp only [zero_add,Z,sub_neg_eq_add,smul_eq_mul]; rw [Angular.scaled_current n T.ne']
  field_simp [T.ne'] <;> ring

theorem boundary_symbol (n : ℕ) (b c s φ : ℝ) :
    Tendsto (fun t=>radialCurrent (extension (fun y=>b+wave n c s y)) φ t+
      (n:ℝ)^2/t*wave n c s φ) (𝓝[>] 0) (𝓝 ((n:ℝ)*((n:ℝ)^2-1)*wave n c s φ)) := by
  apply ((current_finite_symbol n).mul_const (wave n c s φ)).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  rw [mode_radial_current T]; ring

#print axioms physical_wave
#print axioms boundary_symbol
end AdS4CFT3.DiskQES.ConeKernel.Spectrum
