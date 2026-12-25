import AdS4CFT3.DiskQESCovariantExactNormalFirstVariation
import AdS4CFT3.DiskQESAngularCompactChartTrial
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Compact physical chart parameter variation

The exact finite Lorentzian Gram determinant is a smooth
function of both normal jets on the strictly spacelike
open chart. A positive compact radial/angular collar permits
one common parameter neighborhood for every point, even for
simultaneous spatial and temporal variations. The common
compact derivative bound then justifies an actual integrated
first variation, not merely a formal differentiation of the
area density.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem covariant_compact_positive_parameter_strip {S : Set (ℝ×ℝ)} (HS : IsCompact S)
    {D : ℝ×(ℝ×ℝ)→ℝ} {O : Set (ℝ×(ℝ×ℝ))} (HO : IsOpen O)
    (C : ∀z∈O,ContinuousAt D z) (P : ∀x∈S,(0,x)∈O ∧ 0<D (0,x)):
    ∃δ>0,∀s∈Icc (-δ) δ,∀x∈S,(s,x)∈O ∧ 0<D (s,x) := by
  let V:={z | z∈O ∧ 0<D z}
  have V0:IsOpen V:=by
    rw [isOpen_iff_mem_nhds]
    intro z Z
    exact inter_mem (HO.mem_nhds Z.1) ((C z Z.1).eventually (lt_mem_nhds Z.2))
  have Q:({0}:Set ℝ)×ˢS⊆V:=by
    intro z Z
    rcases z with ⟨s,x⟩
    have E:s=0:=Z.1
    subst s
    exact P x Z.2
  obtain ⟨U,W,U0,W0,H0,H1,L⟩:=generalized_tube_lemma isCompact_singleton HS V0 Q
  have U1:U∈𝓝 (0:ℝ):=U0.mem_nhds (H0 (mem_singleton 0))
  obtain ⟨r,r0,rU⟩:=Metric.mem_nhds_iff.mp U1
  refine ⟨r/2,by positivity,?_⟩
  intro s S0 x X
  have B:s∈ball (0:ℝ) r:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr S0).trans_lt (by linarith only [r0])
  exact L ⟨rU B,H1 X⟩

theorem covariant_compact_integrated_parameter_derivative {S : Set (ℝ×ℝ)}
    (HS : IsCompact S) {F G : ℝ→ℝ×ℝ→ℝ} {δ : ℝ} (D : 0<δ)
    (C : ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>F z.1 z.2) (Icc (-δ) δ×ˢS))
    (C1 : ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>G z.1 z.2) (Icc (-δ) δ×ˢS))
    (J : ∀s∈Icc (-δ) δ,∀x∈S,HasDerivAt (fun l=>F l x) (G s x) s):
    HasDerivAt (fun s=>∫x in S,F s x ∂diskMeasure) (∫x in S,G 0 x ∂diskMeasure) 0 := by
  let K:=Icc (-δ) δ
  have KN:K∈𝓝 (0:ℝ):=Icc_mem_nhds (neg_neg_of_pos D) D
  have K0:(0:ℝ)∈K:=⟨(neg_neg_of_pos D).le,D.le⟩
  have FS (s:ℝ) (X:s∈K):ContinuousOn (F s) S:=
    C.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ H=>⟨X,H⟩)
  have GS:ContinuousOn (G 0) S:=
    C1.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ H=>⟨K0,H⟩)
  have IF(s:ℝ) (X:s∈K):Integrable (F s) (diskMeasure.restrict S):=(FS s X).integrableOn_compact HS
  have IG:Integrable (G 0) (diskMeasure.restrict S):=GS.integrableOn_compact HS
  obtain ⟨M,MB⟩:=(isCompact_Icc.prod HS).exists_bound_of_continuousOn C1
  obtain ⟨_,E⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=diskMeasure.restrict S) (F:=F) (F':=G) (bound:=fun _=>M) (s:=K) KN
    (mem_of_superset KN fun s S=>(IF s S).aestronglyMeasurable)
    (IF 0 K0) IG.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem HS.measurableSet] with x X;intro s P;exact MB (s,x) ⟨P,X⟩)
    (integrable_const _)
    (by filter_upwards [ae_restrict_mem HS.measurableSet] with x X;intro s P;exact J s P x X)
  exact E

theorem covariant_normal_area_line_variation_at {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b k r s u v l0 : ℝ)
    (D : 0<determinant t (h+l0*k) (p+l0*r) (q+l0*s) (a+l0*u) (b+l0*v)):
    HasDerivAt (fun l=>temporalFixedSpatialAreaDensity t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v))
      (covariantNormalFirstVariationDensity t (h+l0*k) (p+l0*r) (q+l0*s) (a+l0*u) (b+l0*v) k r s u v) l0 := by
  have A:=actual_covariant_normal_line_area_variation T (h+l0*k) (p+l0*r) (q+l0*s) (a+l0*u) (b+l0*v) k r s u v D
  have E:HasDerivAt (fun l:ℝ=>l-l0) 1 l0:=(hasDerivAt_id' l0).sub_const _
  have X:=A.comp_of_eq l0 E (by simp)
  simp only [sub_self,mul_one] at X
  have FF:((fun l=>temporalFixedSpatialAreaDensity t (h+l0*k+l*k) (p+l0*r+l*r) (q+l0*s+l*s) (a+l0*u+l*u) (b+l0*v+l*v)) ∘ (fun l=>l-l0))=
    (fun l=>temporalFixedSpatialAreaDensity t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v)):=by
      funext l
      simp only [Function.comp_apply]
      congr 1 <;> ring
  rw [FF] at X
  exact X

#print axioms covariant_compact_positive_parameter_strip
#print axioms covariant_compact_integrated_parameter_derivative
#print axioms covariant_normal_area_line_variation_at
end AdS4CFT3.DiskQES.Covariant
