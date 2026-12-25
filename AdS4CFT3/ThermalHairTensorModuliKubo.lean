import AdS4CFT3.ThermalHairTensorModuliThresholdSeed
import AdS4CFT3.ThermalHairTensorModuliThresholdTail
import AdS4CFT3.ThermalHairShearStaticGap

/-!
# The zero-frequency limit of the genuine TT stress response

The ingoing spin-two metric's boundary value tends to one. This is
proved by first matching to the regular undivided Jost field at a finite
radius, then bounding the remaining AdS tail by O(|z|) *uniformly*.
The resulting canonical susceptibility obeys χ(z)/z→R² through the
closed retarded half-plane. No constitutive law or exchanged radial and
frequency limits are assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Filter Set MeasureTheory
open scoped Topology Interval
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

lemma finite_uv_error {h : ℝ→ℂ} {j : ℂ} {cap : ℝ→ℝ} {R d B : ℝ} (rd : R<d)
    (M : ∀ r,R<r → DifferentiableAt ℝ h r) (uv : Tendsto h atTop (𝓝 j))
    (b : 0≤B) (c : ∀ r,0≤cap r) (i : IntegrableOn cap (Ioi d))
    (hcap : ∀ r,d≤r → ‖deriv h r‖≤B*cap r) :
    ‖j-h d‖≤B*(∫x in Ioi d,cap x) := by
  apply le_of_tendsto ((uv.sub_const (h d)).norm)
  filter_upwards [eventually_ge_atTop d] with s e
  have int:IntervalIntegrable cap volume d s:=(intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr
    (i.mono_set (fun _ v=>v.1))
  have h:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=h) (B:=fun x=>B*cap x) e
    (fun x p=>(M x (rd.trans_le p.1)).continuousAt.continuousWithinAt)
    (fun x p=>(M x (rd.trans p.1)).differentiableWithinAt)
    (ae_of_all _ (fun x p=>hcap x p.1.le)) (int.const_mul B)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le e] at h
  exact h.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set i (ae_of_all _ c) (Eventually.of_forall (fun _ p=>p.1))) b)

def puncturedRetarded : Set ℂ := Jost.retardedDomain ∩ {z | z≠0}

theorem metric_drive_threshold (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) :
    Tendsto (source G) (𝓝[puncturedRetarded]0) (𝓝 1) := by
  obtain ⟨d,K,rd,kp,CI,f,B⟩:=uniform_dual_bound G U
  let cap:=thresholdEnvelope R D S
  let C:=R^2*K*(∫x in Ioi d,cap x)
  have sub: puncturedRetarded⊆Jost.retardedDomain:=inter_subset_left
  have small:Tendsto (fun z : ℂ=>C*‖z‖) (𝓝[puncturedRetarded]0) (𝓝 0):=by
    have t:Tendsto (fun z : ℂ=>z) (𝓝[puncturedRetarded]0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using t.norm.const_mul C
  have delta:Tendsto (fun z=>source G z-direct G z d) (𝓝[puncturedRetarded]0) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ small
    filter_upwards [self_mem_nhdsWithin,B.filter_mono (nhdsWithin_mono _ sub)] with z hz bz
    have p:0≤z.re:=hz.1;have n:z≠0:=hz.2
    obtain ⟨W,_,uv,_⟩:=tensor_readout G U pos p n
    have x:=finite_uv_error rd W.smooth uv (B:=R^2*‖z‖*K) (by positivity) (fun _=>norm_nonneg _)
      CI (fun r e=>dual_derivative_bound G p n (rd.trans_le e) (f r e) (bz r e))
    rw [direct_matches_retarded G pos p n rd]
    dsimp [C,cap,thresholdEnvelope];convert x using 1 <;> ring
  have c:=(direct_zero_frequency_limit G rd).mono_left (nhdsWithin_mono _ sub)
  have F:=delta.add c;rw [zero_add] at F
  exact F.congr' (Eventually.of_forall fun z=>sub_add_cancel _ _)

lemma auxiliary_static_momentum (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S) :
    Shear.responseCurve G 0 0=1 := by
  let ψ:=Shear.staticShear G 0 1 0
  have W:Shear.Master R 0 0 D S ψ:=Shear.incoming_master G 0 1 (by norm_num)
  obtain ⟨v,f⟩:=Shear.static_tip_data G 0
  have K (r : ℝ) (p : R<r) : HasDerivAt (Shear.flux S ψ) 0 r:=by simpa [Shear.waveLoad] using W.wave r p
  obtain ⟨c,H⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p=>(K r p).differentiableAt.differentiableWithinAt) (fun r p=>(K r p).deriv)
  have c0:c=0:=tendsto_nhds_unique (show Tendsto (Shear.flux S ψ) (𝓝[>]R) (𝓝 c) from tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with r p using (H r p).symm)) f
  rw [c0] at H
  have der0 (r : ℝ) (p : R<r) : deriv ψ r=0:=
    (mul_eq_zero.mp (H r p)).resolve_left (Complex.ofReal_ne_zero.mpr (Shear.shearP_pos G.optical.radius G.optical.positive p).ne')
  obtain ⟨b,J⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p=>(W.field r p).differentiableWithinAt) (fun r p=>der0 r p)
  have b1:b=1:=tendsto_nhds_unique (show Tendsto ψ (𝓝[>]R) (𝓝 b) from tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with r p using (J r p).symm)) v
  rw [b1] at J
  apply tendsto_nhds_unique (W.boundary_readout U).2
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop R] with r p
  rw [H r p,J r p];ring

theorem canonical_kubo (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) :
    Tendsto (fun z=>susceptibility G z/z) (𝓝[puncturedRetarded]0) (𝓝 ((R:ℂ)^2)) := by
  have π:=(Shear.strong_readouts_continuous G U 0).2 0 (show (0:ℂ)∈Jost.retardedDomain by simp [Jost.retardedDomain])
  rw [ContinuousWithinAt,auxiliary_static_momentum G U] at π
  have b:=π.mono_left (nhdsWithin_mono _ (show puncturedRetarded⊆Jost.retardedDomain from inter_subset_left))
  have e:=(b.const_mul ((R:ℂ)^2)).div (metric_drive_threshold G U pos) one_ne_zero
  simp only [mul_one,div_one] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have n:z≠0:=hz.2
  unfold susceptibility response
  change (R:ℂ)^2*Shear.responseCurve G 0 z/source G z=(R:ℂ)^2*z*Shear.responseCurve G 0 z/source G z/z
  by_cases j:source G z=0
  · simp [j]
  · field_simp [n,j] <;> ring

#print axioms canonical_kubo
end AdS4CFT3.Scalar.Thermal.TensorModuli
