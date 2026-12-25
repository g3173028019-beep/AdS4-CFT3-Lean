import AdS4CFT3.ThermalHairPolarRenormalizationGroupResponse
import AdS4CFT3.ThermalHairPolarGenuineRetardedStress

/-!
# BF scale changes relabel the same actual bulk wave

The strong BF boundary packet contains a logarithmically weighted
normal remainder, not just the leading value expansion. Prove that
both remainder limits survive a constant change of the reference
logarithm. Thus the scale/contact laws of the previously computed
five-dimensional spectral matrix hold for one and the same actual
incoming wave, and cannot manufacture or destroy a physical mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem BFPacket.change_reference {l n b s : ℝ→ℂ} {w : ℝ→Cell} {α β c : ℂ} (L : Scale l b)
    (W : BFPacket l b s w α β) (shift : ∀ᶠ r in atTop,n r=l r-c) :
    BFPacket n b s w α (β+c*α) :=by
  let d:=fun r=>fieldN b s w r-α
  have o:Tendsto (fun r=>l r*d r) atTop (𝓝 0):=W.normal
  have d₀:Tendsto d atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(l r*d r)*(l r)⁻¹) atTop (𝓝 0) from by simpa only [zero_mul] using o.mul L.inverse).congr'
    filter_upwards [L.nonzero] with r nz;field_simp [nz]
  constructor
  · apply (W.response.add_const (c*α)).congr'
    filter_upwards [shift] with r eq;change b r*w r 3-l r*α+c*α=b r*w r 3-n r*α;rw [eq];ring
  · change Tendsto (fun r=>n r*d r) atTop (𝓝 0)
    apply (show Tendsto (fun r=>l r*d r-c*d r) atTop (𝓝 0) from by simpa using o.sub (d₀.const_mul c)).congr'
    filter_upwards [shift] with r eq;rw [eq];ring

theorem actual_reference_step {μ ν : ℝ} (mp : 0<μ) (np : 0<ν) :
    ∀ᶠ r : ℝ in atTop,reField (fun x=>Real.log (x/ν)) r=reField (fun x=>Real.log (x/μ)) r-scaleStep μ ν :=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  dsimp only [reField];rw [scaleStep_difference mp np,Real.log_div rp.ne' np.ne',Real.log_div rp.ne' mp.ne']
  push_cast;ring

theorem same_wave_at_scale {R γ lam μ ν : ℝ} {d s Z p pot M τ : ℝ→ℝ} {z : ℂ} (U : BoundaryChannels)
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced} (mp : 0<μ) (np : 0<ν)
    (W : TracedMode R γ lam d s Z p pot M (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (fun r=>exp (z*(τ r:ℂ))) z
      (U.m z) (U.h z) (U.j z) (U.alpha z) (U.betaAt μ z) w a t) :
    TracedMode R γ lam d s Z p pot M (fun r=>Real.log (r/ν)) (fun r=>r^(3/2:ℝ)) (fun r=>exp (z*(τ r:ℂ))) z
      (U.m z) (U.h z) (U.j z) (U.alpha z) (U.betaAt ν z) w a t :=by
  refine ⟨W.physical,W.horizon,W.geometry,?_,W.decay⟩
  rw [(rate_contact_row U γ lam 0 0 0 mp np z).1]
  exact BFPacket.change_reference (actual_log_scale mp) W.scalar (actual_reference_step mp np)

theorem at_frequency_scale_iff {R g γ lam μ ν : ℝ} {d s Z φ p τ : ℝ→ℝ} {z : ℂ} {U : BoundaryChannels}
    (mp : 0<μ) (np : 0<ν) :
    AtFrequency R g γ lam μ d s Z φ p τ z U ↔ AtFrequency R g γ lam ν d s Z φ p τ z U :=by
  constructor
  · rintro ⟨w,a,t,q⟩;exact ⟨w,a,t,same_wave_at_scale U mp np q⟩
  · rintro ⟨w,a,t,q⟩;exact ⟨w,a,t,same_wave_at_scale U np mp q⟩

theorem normalized_mixed_rescaling {R g γ lam μ ν : ℝ} {d s Z φ p τ : ℝ→ℝ} {z A B κ m j : ℂ} {U V K : BoundaryChannels}
    (mp : 0<μ) (np : 0<ν) (W : AtFrequency R g γ lam μ d s Z φ p τ z K)
    (M : K.m z=m) (J : K.source κ μ z=j)
    (response : K.mixFields γ lam A B κ μ z=(mixedMatrix U V κ μ).tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j z) :
    let ℓ:=scaleStep μ ν
    AtFrequency R g γ lam ν d s Z φ p τ z K ∧ K.m z=m ∧ K.source (κ+ℓ) ν z=j ∧
      K.mixFields γ lam A (B+ℓ*A) (κ+ℓ) ν z=(mixedMatrix U V (κ+ℓ) ν).tensor
        (U.mixFields γ lam A (B+ℓ*A) (κ+ℓ) ν) (V.mixFields γ lam A (B+ℓ*A) (κ+ℓ) ν) m j z :=by
  have same:=rate_contact_row K γ lam A B κ mp np z
  dsimp only
  refine ⟨(at_frequency_scale_iff mp np).mp W,M,same.2.1.trans J,?_⟩
  rw [same.2.2,congrFun (running_mixed_tensor U V γ lam A B κ mp np m j) z];exact response

#print axioms same_wave_at_scale
#print axioms normalized_mixed_rescaling
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
