import AdS4CFT3.DiskQESCovariantCompactVariationAnalysis

/-! # Compact physical-collar integration at interior line parameters

Dominated differentiation for the real compact physical
collar is valid at each interior parameter of a genuine
uniform positive strip. This permits two successive
differentiations without a fake interchange of the
noncompact cutoff limit and variations. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem covariant_compact_integrated_parameter_derivative_at {S : Set (ℝ×ℝ)}
    (HS : IsCompact S) {F G : ℝ→ℝ×ℝ→ℝ} {δ s : ℝ} (T : s∈Ioo (-δ) δ)
    (C : ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>F z.1 z.2) (Icc (-δ) δ×ˢS))
    (C1 : ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>G z.1 z.2) (Icc (-δ) δ×ˢS))
    (J : ∀v∈Icc (-δ) δ,∀x∈S,HasDerivAt (fun l=>F l x) (G v x) v):
    HasDerivAt (fun v=>∫x in S,F v x ∂diskMeasure) (∫x in S,G s x ∂diskMeasure) s := by
  let r:=min (s+δ) (δ-s)
  have R:0<r:=lt_min (by linarith only [T.1]) (by linarith only [T.2])
  have V:∀u∈Icc (-r) r,s+u∈Icc (-δ) δ:=by
    intro u U
    have A:r≤s+δ:=min_le_left _ _
    have B:r≤δ-s:=min_le_right _ _
    exact ⟨by linarith only [U.1,A],by linarith only [U.2,B]⟩
  have E:MapsTo (fun z:ℝ×(ℝ×ℝ)=>(s+z.1,z.2)) (Icc (-r) r×ˢS) (Icc (-δ) δ×ˢS):=by
    intro z Z;exact ⟨V z.1 Z.1,Z.2⟩
  have E0:Continuous (fun z:ℝ×(ℝ×ℝ)=>(s+z.1,z.2)):=(continuous_const.add continuous_fst).prodMk continuous_snd
  have C0:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>F (s+z.1) z.2) (Icc (-r) r×ˢS):=C.comp E0.continuousOn E
  have C2:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>G (s+z.1) z.2) (Icc (-r) r×ˢS):=C1.comp E0.continuousOn E
  have J0:∀v∈Icc (-r) r,∀x∈S,HasDerivAt (fun l=>F (s+l) x) (G (s+v) x) v:=by
    intro v W x X
    have A:HasDerivAt (fun l:ℝ=>s+l) 1 v:=(hasDerivAt_id' v).const_add s
    have H:HasDerivAt (fun l:ℝ=>F (s+l) x) (G (s+v) x*1) v:=
      (J (s+v) (V _ W) x X).comp v A
    rwa [mul_one] at H
  have A:=covariant_compact_integrated_parameter_derivative HS R C0 C2 J0
  have B:HasDerivAt (fun v:ℝ=>v-s) 1 s:=(hasDerivAt_id' s).sub_const s
  have A0:=A.comp_of_eq s B (by simp)
  simp only [add_zero,sub_self,mul_one] at A0
  have E1:((fun u=>∫x in S,F (s+u) x ∂diskMeasure) ∘ (fun v:ℝ=>v-s))=
      fun v=>∫x in S,F v x ∂diskMeasure:=by
    funext v
    change (∫x in S,F (s+(v-s)) x ∂diskMeasure)=_
    rw [show s+(v-s)=v by ring]
  rw [E1] at A0
  exact A0

#print axioms covariant_compact_integrated_parameter_derivative_at
end AdS4CFT3.DiskQES.Covariant
