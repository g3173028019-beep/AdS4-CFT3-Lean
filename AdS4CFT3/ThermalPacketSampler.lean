import AdS4CFT3.ThermalPacketGrowth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of finite-band spectral integrals on the genuine
measurable Robin branch; parameter compactness is obtained without
assuming the selected root is differentiable or smoothing it numerically. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

abbrev ModePoint:=ℝ×ℝ
def label (s κ k:ℝ):ModePoint:=(k,bandRate s κ k)
def modeBox (s κ b:ℝ):Set ModePoint:=Icc 0 b ×ˢ Icc 0 (bandRate s κ 0)
lemma modeBox_eq (s κ b:ℝ):modeBox s κ b=Icc 0 b ×ˢ Icc 0 (bandRate s κ 0):=rfl
lemma modeBox_comp (s κ b:ℝ):IsCompact (modeBox s κ b):=by rw[modeBox_eq];exact isCompact_Icc.prod isCompact_Icc
lemma label_inside {s:ℝ}(S:0<s)(U:s<1)(κ:ℝ){k b:ℝ}(K:k∈Ioo 0 b):label s κ k∈modeBox s κ b:=by
  rw[modeBox_eq];exact ⟨⟨K.1.le,K.2.le⟩,raw_nonneg s κ (max k 0),(bandRate_anti S U κ) K.1.le⟩
lemma label_meas {s:ℝ}(S:0<s)(U:s<1)(κ:ℝ):Measurable (label s κ):=measurable_id.prodMk (bandRate_meas S U κ)
def sampleInt (s κ b:ℝ)(F:ModePoint×ℝ→ℂ)(x:ℝ):ℂ:=∫k in Ioo (0:ℝ) b,F (label s κ k,x)
def sampleBox (s κ b l h:ℝ):Set (ModePoint×ℝ):=modeBox s κ b ×ˢ Icc l h
lemma sampleBox_comp (s κ b l h:ℝ):IsCompact (sampleBox s κ b l h):=(modeBox_comp s κ b).prod isCompact_Icc
lemma sample_meas {s κ b l h x:ℝ}(S:0<s)(U:s<1)(X:x∈Icc l h){F:ModePoint×ℝ→ℂ}(A:ContinuousOn F (sampleBox s κ b l h)):
    AEStronglyMeasurable (fun k=>F (label s κ k,x)) (volume.restrict (Ioo 0 b)):=by
  classical
  let B:=sampleBox s κ b l h
  have M:Measurable (B.piecewise F 0):=A.measurable_piecewise continuousOn_const (sampleBox_comp _ _ _ _ _).isClosed.measurableSet
  apply (M.comp ((label_meas S U κ).prodMk (measurable_const (a:=x)))).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
  exact Set.piecewise_eq_of_mem (f:=F) (g:=0) B ⟨label_inside S U κ K,X⟩
lemma sample_integrable {s κ b l h x:ℝ}(S:0<s)(U:s<1)(X:x∈Icc l h){F:ModePoint×ℝ→ℂ}(A:ContinuousOn F (sampleBox s κ b l h)):
    IntegrableOn (fun k=>F (label s κ k,x)) (Ioo 0 b):=by
  obtain ⟨C,L⟩:=(sampleBox_comp _ _ _ _ _).exists_bound_of_continuousOn A
  apply (integrableOn_const (C:=C) (by simp [Real.volume_Ioo])).mono' (sample_meas S U X A)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
  exact L _ ⟨label_inside S U κ K,X⟩
lemma sample_deriv {s κ b l h x:ℝ}(S:0<s)(U:s<1)(X:x∈Ioo l h){F D:ModePoint×ℝ→ℂ}
    (A:ContinuousOn F (sampleBox s κ b l h))(J:ContinuousOn D (sampleBox s κ b l h))
    (H:∀k∈Ioo (0:ℝ) b,∀v∈Icc l h,HasDerivAt (fun u=>F (label s κ k,u)) (D (label s κ k,v)) v):
    HasDerivAt (sampleInt s κ b F) (sampleInt s κ b D x) x:=by
  obtain ⟨C,L⟩:=(sampleBox_comp _ _ _ _ _).exists_bound_of_continuousOn J
  let B:Set ℝ:=Icc l h;have BX:B∈𝓝 x:=Icc_mem_nhds X.1 X.2
  have V:∀ᶠ v in 𝓝 x,v∈B:=BX
  have Z:∀ᵐ k∂volume.restrict (Ioo (0:ℝ) b),∀v∈B,‖D (label s κ k,v)‖≤C:=ae_restrict_mem measurableSet_Ioo |>.mono fun k K v Y=>L _ ⟨label_inside S U κ K,Y⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun v k=>F (label s κ k,v)) (F':=fun v k=>D (label s κ k,v)) (bound:=fun _=>C) BX
    (V.mono fun _ Y=>sample_meas S U Y A) (sample_integrable S U (Ioo_subset_Icc_self X) A) (sample_meas S U (Ioo_subset_Icc_self X) J)
    Z (integrableOn_const (C:=C) (by simp [Real.volume_Ioo])) (ae_restrict_mem measurableSet_Ioo |>.mono H)).2
lemma sample_jets {s κ b l h x:ℝ}(S:0<s)(U:s<1)(X:x∈Ioo l h){F D E:ModePoint×ℝ→ℂ}
    (A:ContinuousOn F (sampleBox s κ b l h))(J:ContinuousOn D (sampleBox s κ b l h))(K:ContinuousOn E (sampleBox s κ b l h))
    (H:∀k∈Ioo (0:ℝ) b,∀v∈Icc l h,HasDerivAt (fun u=>F (label s κ k,u)) (D (label s κ k,v)) v)
    (V:∀k∈Ioo (0:ℝ) b,∀v∈Icc l h,HasDerivAt (fun u=>D (label s κ k,u)) (E (label s κ k,v)) v):
    deriv (sampleInt s κ b F) x=sampleInt s κ b D x ∧ deriv (deriv (sampleInt s κ b F)) x=sampleInt s κ b E x:=by
  refine ⟨(sample_deriv S U X A J H).deriv,?_⟩
  have Q:deriv (sampleInt s κ b F) =ᶠ[𝓝 x] sampleInt s κ b D:=by
    filter_upwards [isOpen_Ioo.mem_nhds X] with y Y using (sample_deriv S U Y A J H).deriv
  rw[Q.deriv_eq,(sample_deriv S U X J K V).deriv]

end
end AdS4CFT3.Scalar.Thermal
