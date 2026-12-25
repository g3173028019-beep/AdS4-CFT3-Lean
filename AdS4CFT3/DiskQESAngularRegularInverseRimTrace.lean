import AdS4CFT3.DiskQESAngularRegularInverseAnchoredPrimitive
import AdS4CFT3.DiskQESAngularSmoothRadialCriticalInverse

/-!
# True rim vanishing of regular unweighted inverse representatives from physical L² energy

The physical radial and angular weights both dominate
a positive multiple of t⁻² near the conformal rim.
Any continuous slice with nonzero rim trace would
therefore have nonintegrable weighted squared
energy. Fubini yields zero traces almost everywhere
in angle; continuity and genuine angular periodicity
extend this to every chart representative. In
particular the angular rim trace in the anchored
primitive theorem is derived, not assumed, for
regular physical inverse fields.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

set_option maxHeartbeats 800000 in
theorem actual_continuous_rim_zero_of_weighted_energy {w f : ℝ→ℝ}
    (C : ContinuousAt f 0)
    (W : ∀t∈Ioo (0:ℝ) (1/2),1/(2*t^2)≤w t)
    (I : IntegrableOn (fun t=>w t*(f t)^2) (Ioo (0:ℝ) 1) volume):
    f 0=0 := by
  by_contra N
  let c:=|f 0|/2
  have C0:0<c:=div_pos (abs_pos.mpr N) (by norm_num)
  have B:∀ᶠt:ℝ in 𝓝 0,dist (f t) (f 0)<c:=Metric.tendsto_nhds.mp C.tendsto c C0
  obtain ⟨r,R,L⟩:=Metric.mem_nhds_iff.mp B
  let b:=min (r/2) (1/4)
  have B0:0<b:=lt_min (by positivity) (by norm_num)
  have B1:b≤1/4:=min_le_right _ _
  have B2:b≤r/2:=min_le_left _ _
  have S:Ioo (0:ℝ) b⊆Ioo (0:ℝ) 1:=fun t T=>⟨T.1,by linarith only [T.2,B1]⟩
  have I0:IntegrableOn (fun t=>w t*(f t)^2) (Ioo (0:ℝ) b) volume:=I.mono_set S
  have J:IntegrableOn (fun t:ℝ=>(c^2/2)/(t-0)) (Ioo (0:ℝ) b) volume:=by
    apply I0.mono'
    · exact (show Measurable (fun t:ℝ=>(c^2/2)/(t-0)) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
      have X:0<t:=T.1
      have T0:t∈Ioo (0:ℝ) (1/2):=⟨X,by linarith only [T.2,B1]⟩
      have E:dist t 0<r:=by
        rw [Real.dist_eq,sub_zero,abs_of_pos X]
        linarith only [T.2,B2,R]
      have V:=L E
      change dist (f t) (f 0)<c at V
      rw [Real.dist_eq] at V
      have K:c≤|f t|:=by
        have A:=abs_add_le (f t) (f 0-f t)
        rw [show f t+(f 0-f t)=f 0 by ring,abs_sub_comm (f 0)] at A
        unfold c at *
        linarith only [A,V]
      have Q:c^2≤(f t)^2:=by
        have A: c^2≤|f t|^2:=(sq_le_sq₀ C0.le (abs_nonneg _)).mpr K
        rwa [sq_abs] at A
      have U:0≤w t:=(div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg t))).trans (W t T0)
      rw [sub_zero,Real.norm_of_nonneg (div_nonneg (by positivity) X.le)]
      have P:c^2/(2*t^2)≤w t*(f t)^2:=by
        have E:=mul_le_mul (W t T0) Q (sq_nonneg c) U
        convert E using 1 <;>ring
      refine le_trans ?_ P
      apply (div_le_div_iff₀ X (mul_pos (by norm_num) (sq_pos_of_pos X))).mpr
      nlinarith only [mul_nonneg (sq_nonneg c) (mul_nonneg X.le (show 0≤1-t by linarith only [T0.2]))]
  exact actual_shifted_simple_pole_not_integrable (a:=0) B0 (by positivity : 0<c^2/2) (by simpa only [zero_add] using J)

theorem actual_regular_disk_rim_trace_zero {w : ℝ→ℝ} {R : ℝ×ℝ→ℝ}
    (C : Continuous R) (P : CirclePeriodicGraph (compactChartGraph R))
    (W : ∀t∈Ioo (0:ℝ) (1/2),1/(2*t^2)≤w t)
    (I : Integrable (fun x:ℝ×ℝ=>w x.1*(R x)^2) diskMeasure) (φ : ℝ):
    R (0,φ)=0 := by
  unfold diskMeasure at I
  have B0:∀ᵐθ ∂volume.restrict (Ioc (0:ℝ) (2*π)),R (0,θ)=0:=by
    filter_upwards [I.prod_left_ae] with θ X
    exact actual_continuous_rim_zero_of_weighted_energy (C.comp (continuous_id.prodMk continuous_const)).continuousAt W X
  have Z: (fun x:ℝ×ℝ=>R (0,x.2))=ᵐ[diskMeasure] 0:=by
    unfold diskMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (C.measurable.comp (measurable_const.prodMk measurable_snd)) measurable_const)).mpr
    exact ae_of_all _ fun _=>B0
  have C0:Continuous (fun x:ℝ×ℝ=>R (0,x.2)):=C.comp (continuous_const.prodMk continuous_snd)
  have L:∀θ∈Ioo (0:ℝ) (2*π),R (0,θ)=0:=by
    intro θ T
    exact actual_continuous_disk_ae_zero_interior C0 Z (x:=(1/2,θ)) (by norm_num) T
  have C1:Continuous (fun θ:ℝ=>R (0,θ)):=C.comp (continuous_const.prodMk continuous_id)
  have K:IsClosed {θ:ℝ | R (0,θ)=0}:=isClosed_eq C1 continuous_const
  have U:closure (Ioo (0:ℝ) (2*π))⊆{θ:ℝ | R (0,θ)=0}:=closure_minimal L K
  rw [closure_Ioo (ne_of_lt two_pi_pos)] at U
  obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
  have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
  have Q:Function.Periodic (fun θ:ℝ=>R (0,θ)) (2*π):=fun θ=>P 0 θ
  exact ((Q.zsmul n) φ).symm.trans (U N0)

theorem physical_radial_weight_rim_lower {t : ℝ} (T : t∈Ioo (0:ℝ) (1/2)):
    1/(2*t^2)≤radialWeight t := by
  unfold radialWeight ang
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos T.1)) (sq_pos_of_pos T.1)).mpr
  have H:t^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ T.1.le T.2.le 2
  nlinarith only [H,mul_nonneg (show 0≤1/2-t^2 by linarith only [H]) (sq_nonneg t)]

theorem physical_angular_weight_rim_lower {t : ℝ} (T : t∈Ioo (0:ℝ) (1/2)):
    1/(2*t^2)≤angularWeight t := by
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans (by norm_num)⟩
  unfold angularWeight
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos T.1))
      (mul_pos (sq_pos_of_pos T.1) (ang_pos X))).mpr
  unfold ang
  nlinarith only [sq_nonneg t,sq_nonneg (t^2)]

theorem actual_regular_inverse_weighted_radial_energy {u : DiskEnergyHilbert} {R : ℝ×ℝ→ℝ}
    (V : weakPhysicalUnweightedRadial u=ᵐ[diskMeasure] R):
    Integrable (fun x=>radialWeight x.1*(R x)^2) diskMeasure := by
  apply ((Lp.memLp (u 0)).integrable_sq).congr
  filter_upwards [V,ae_actual_depth] with x Y X
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  rw [←Y]
  unfold weakPhysicalUnweightedRadial
  rw [div_pow,sq_sqrt P.le]
  field_simp [P.ne']

theorem actual_regular_inverse_weighted_angular_energy {u : DiskEnergyHilbert} {A : ℝ×ℝ→ℝ}
    (V : weakPhysicalUnweightedAngular u=ᵐ[diskMeasure] A):
    Integrable (fun x=>angularWeight x.1*(A x)^2) diskMeasure := by
  apply ((Lp.memLp (u 1)).integrable_sq).congr
  filter_upwards [V,ae_actual_depth] with x Y X
  have P:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  rw [←Y]
  unfold weakPhysicalUnweightedAngular
  rw [div_pow,sq_sqrt P.le]
  field_simp [P.ne']

theorem actual_regular_inverse_radial_rim_zero {u : DiskEnergyHilbert} {R : ℝ×ℝ→ℝ}
    (C : Continuous R) (P : CirclePeriodicGraph (compactChartGraph R))
    (V : weakPhysicalUnweightedRadial u=ᵐ[diskMeasure] R) (φ : ℝ):
    R (0,φ)=0:=
  actual_regular_disk_rim_trace_zero C P (fun _=>physical_radial_weight_rim_lower)
    (actual_regular_inverse_weighted_radial_energy V) φ

theorem actual_regular_inverse_angular_rim_zero {u : DiskEnergyHilbert} {A : ℝ×ℝ→ℝ}
    (C : Continuous A) (P : CirclePeriodicGraph (compactChartGraph A))
    (V : weakPhysicalUnweightedAngular u=ᵐ[diskMeasure] A) (φ : ℝ):
    A (0,φ)=0:=
  actual_regular_disk_rim_trace_zero C P (fun _=>physical_angular_weight_rim_lower)
    (actual_regular_inverse_weighted_angular_energy V) φ

#print axioms actual_regular_inverse_radial_rim_zero
#print axioms actual_regular_inverse_angular_rim_zero
end AdS4CFT3.DiskQES.Angular
