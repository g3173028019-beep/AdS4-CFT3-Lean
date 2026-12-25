import AdS4CFT3.DiskQESAngularRegularInverseRimTrace
import AdS4CFT3.DiskQESAngularFinitePositiveModeAxisTrace

/-! # True zero axial angular trace of a regular inverse slope

The angular energy weight has a simple pole at t=1.
A continuous nonzero angular inverse trace there
would force logarithmically divergent energy. Actual
slice Fubini and angular periodicity give the zero
trace everywhere. This prepares a uniform scaled
gradient bound without imposing a separate axial
condition or artificial cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

set_option maxHeartbeats 800000 in
theorem actual_continuous_simple_pole_trace_zero {w f : ℝ→ℝ}
    (C : ContinuousAt f 0)
    (W : ∀t∈Ioo (0:ℝ) (1/2),1/(2*t)≤w t)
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
      have U:0≤w t:=(div_nonneg zero_le_one (mul_nonneg (by norm_num) X.le)).trans (W t T0)
      rw [sub_zero,Real.norm_of_nonneg (div_nonneg (by positivity) X.le)]
      have P:c^2/(2*t)≤w t*(f t)^2:=by
        have E:=mul_le_mul (W t T0) Q (sq_nonneg c) U
        convert E using 1 <;>ring
      exact (show (c^2/2)/t=c^2/(2*t) by ring).trans_le P
  exact actual_shifted_simple_pole_not_integrable (a:=0) B0 (by positivity : 0<c^2/2) (by simpa only [zero_add] using J)

theorem actual_regular_disk_axis_trace_zero {w : ℝ→ℝ} {R : ℝ×ℝ→ℝ}
    (C : Continuous R) (P : CirclePeriodicGraph (compactChartGraph R))
    (W : ∀t∈Ioo (0:ℝ) 1,1/(2*(1-t))≤w t)
    (I : Integrable (fun x:ℝ×ℝ=>w x.1*(R x)^2) diskMeasure) (φ : ℝ):
    R (1,φ)=0 := by
  unfold diskMeasure at I
  have B0:∀ᵐθ ∂volume.restrict (Ioc (0:ℝ) (2*π)),R (1,θ)=0:=by
    filter_upwards [I.prod_left_ae] with θ X
    have Z:IntervalIntegrable (fun t=>w t*(R (t,θ))^2) volume 0 1:=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr X
    have Y:IntervalIntegrable (fun t=>w (1-t)*(R (1-t,θ))^2) volume 0 1:=by
      simpa only [sub_self,sub_zero] using (Z.comp_sub_left 1).symm
    have CW:Continuous (fun t:ℝ=>R (1-t,θ)):=C.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    have WW:∀t∈Ioo (0:ℝ) (1/2),1/(2*t)≤w (1-t):=by
      intro t T
      have V:1-t∈Ioo (0:ℝ) 1:=⟨by linarith only [T.2],by linarith only [T.1]⟩
      simpa only [sub_sub_cancel] using W (1-t) V
    simpa only [sub_zero] using actual_continuous_simple_pole_trace_zero CW.continuousAt WW
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp Y)
  have Z: (fun x:ℝ×ℝ=>R (1,x.2))=ᵐ[diskMeasure] 0:=by
    unfold diskMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (C.measurable.comp (measurable_const.prodMk measurable_snd)) measurable_const)).mpr
    exact ae_of_all _ fun _=>B0
  have C0:Continuous (fun x:ℝ×ℝ=>R (1,x.2)):=C.comp (continuous_const.prodMk continuous_snd)
  have L:∀θ∈Ioo (0:ℝ) (2*π),R (1,θ)=0:=by
    intro θ T
    exact actual_continuous_disk_ae_zero_interior C0 Z (x:=(1/2,θ)) (by norm_num) T
  have C1:Continuous (fun θ:ℝ=>R (1,θ)):=C.comp (continuous_const.prodMk continuous_id)
  have K:IsClosed {θ:ℝ | R (1,θ)=0}:=isClosed_eq C1 continuous_const
  have U:closure (Ioo (0:ℝ) (2*π))⊆{θ:ℝ | R (1,θ)=0}:=closure_minimal L K
  rw [closure_Ioo (ne_of_lt two_pi_pos)] at U
  obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
  have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
  have Q:Function.Periodic (fun θ:ℝ=>R (1,θ)) (2*π):=fun θ=>P 1 θ
  exact ((Q.zsmul n) φ).symm.trans (U N0)

theorem actual_regular_inverse_angular_axis_zero {u : DiskEnergyHilbert} {A : ℝ×ℝ→ℝ}
    (C : Continuous A) (P : CirclePeriodicGraph (compactChartGraph A))
    (V : weakPhysicalUnweightedAngular u=ᵐ[diskMeasure] A) (φ : ℝ):
    A (1,φ)=0:=
  actual_regular_disk_axis_trace_zero C P (fun _=>physical_axis_angular_weight_lower)
    (actual_regular_inverse_weighted_angular_energy V) φ

#print axioms actual_regular_inverse_angular_axis_zero
end AdS4CFT3.DiskQES.Angular
