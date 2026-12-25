import AdS4CFT3.BulkDiskMaxwellAffineMetricMoment
import AdS4CFT3.BulkDiskMaxwellShearedKernel

/-! # Common-metric neighborhood for the genuinely inhomogeneous disk
The archived rationalized FG density is continuous jointly also when
the metric coefficient depends on the ray angle. Compactness supplies
one metric neighborhood on the entire hemisphere: vary after both
integrations, then compare with the independent Maxwell stress.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine

def observedArea (p : Profile) (c R x y η : ℝ) :=
  ∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,rawRT (fg p c R x y θ) η t

theorem all_rays (p : Profile) (c R x y : ℝ) : HasDerivAt (observedArea p c R x y) (moment p c R x y) 0 := by
  let S:=fg p c R x y
  have C {X : Type} [TopologicalSpace X] {θ t : X→ℝ} (H : Continuous θ) (T : Continuous t) :
      Continuous (fun v=>S (θ v) (t v)) := by unfold S fg charge; dsimp; fun_prop
  let f:=fun (v:ℝ×ℝ) (θ:ℝ)=>responseKernel (S θ) v.1 v.2
  have J : Continuous (fun z:(ℝ×ℝ)×ℝ=>f z.1 z.2) := by
    let t:=fun z:(ℝ×ℝ)×ℝ=>z.1.2; let η:=fun z:(ℝ×ℝ)×ℝ=>z.1.1; let θ:=fun z:(ℝ×ℝ)×ℝ=>z.2
    have E : Continuous η:=continuous_fst.comp continuous_fst
    have T : Continuous t:=continuous_snd.comp continuous_fst
    have H : Continuous θ:=continuous_snd
    have s:=C H T
    have C1 : Continuous (fun _:(ℝ×ℝ)×ℝ=>(1:ℝ)):=continuous_const
    have U:=(C1.add ((E.mul (T.pow 2)).mul s)).mul (C1.add ((E.mul (T.pow 4)).mul s))
    have N:=((C1.add (T.pow 2)).mul s).add ((E.mul (T.pow 4)).mul (s.pow 2))
    exact N.div (continuous_const.add U.sqrt) (fun z=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)))
  have A:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) J 0 (2*π)
  have D:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun η t=>∫θ in (0:ℝ)..2*π,f (η,t) θ) A 0 1
  let U:=fun v:ℝ×(ℝ×ℝ)=>(1+v.1*v.2.1^2*S v.2.2 v.2.1)*(1+v.1*v.2.1^4*S v.2.2 v.2.1)
  have E : Continuous (fun v:ℝ×(ℝ×ℝ)=>v.1):=continuous_fst
  have T : Continuous (fun v:ℝ×(ℝ×ℝ)=>v.2.1):=continuous_fst.comp continuous_snd
  have H : Continuous (fun v:ℝ×(ℝ×ℝ)=>v.2.2):=continuous_snd.comp continuous_snd
  have s:=C H T
  have UC : Continuous U:=(continuous_const.add ((E.mul (T.pow 2)).mul s)).mul (continuous_const.add ((E.mul (T.pow 4)).mul s))
  have K : IsCompact DiskShear.rectangle:=isCompact_Icc.prod isCompact_Icc
  have W:=DiskShear.compact_positive (F:=U) K UC (fun z _=>by simp [U])
  have B : (∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,f (0,t) θ)=moment p c R x y := by
    unfold moment; apply intervalIntegral.integral_congr; intro t _; apply intervalIntegral.integral_congr; intro θ _
    norm_num [f,responseKernel,S]
  have base : observedArea p c R x y 0=0 := by simp [observedArea,rawRT]
  rw [←B]; apply hasDerivAt_iff_tendsto_slope.mpr
  apply (D.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,W.filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))] with η N V
  have nz : η≠0:=by simpa using N
  have X : observedArea p c R x y η=η*∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,f (η,t) θ := by
    unfold observedArea; rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr_uIoo
    intro t ht; rw [uIoo_of_le zero_le_one] at ht; dsimp only; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ hθ; rw [uIcc_of_le (by positivity : 0≤2*π)] at hθ
    exact kernel_identity ht.1 (V (t,θ) ⟨Ioo_subset_Icc_self ht,hθ⟩).le
  rw [slope_def_field,X,base,sub_zero,sub_zero]; field_simp [nz]

theorem true_metric_response {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (p : Profile) (x y : ℝ) : HasDerivAt (fun η:ℝ=> -(L^2/(4*G))*observedArea p (π*G/(g2*L^2)) R x y η)
      (wedge L g2 R p x y) 0 := by
  apply ((all_rays p _ R x y).const_mul (-(L^2/(4*G)))).congr_deriv
  exact metric_bulk_match LP GP g rp p x y

#print axioms true_metric_response
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
