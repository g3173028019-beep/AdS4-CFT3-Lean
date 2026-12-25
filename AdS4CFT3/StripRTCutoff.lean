import AdS4CFT3.StripRTGamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Genuine regulated strip area and holographic mutual information.
The original pullback metric integral minus 1/ε per branch has the
derived finite limit. All geometric comparisons use the same local UV
counterterm. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real Set MeasureTheory Filter
open scoped Topology

def cutBranch (p:ℝ→ℝ)(ε:ℝ):ℝ:=(∫t in ε..1,areaDensity t (p t))-1/ε

theorem regulated_branch_exact {p:ℝ→ℝ}(hp:admissible p){ε:ℝ}(he:ε∈Ioo (0:ℝ) 1):
    cutBranch p ε= (∫t in ε..1,counterDensity t (p t))-1:=by
  have ci:IntervalIntegrable (fun t=>counterDensity t (p t)) volume ε 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact hp.2.mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have ic:IntervalIntegrable (fun t:ℝ=>1/t^2) volume ε 1:=
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by rw [uIcc_of_le he.2.le] at ht;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')).intervalIntegrable)
  have area:(∫t in ε..1,areaDensity t (p t))=∫t in ε..1,counterDensity t (p t)+1/t^2:=by
    apply intervalIntegral.integral_congr
    intro t ht;rw [uIcc_of_le he.2.le] at ht
    change areaDensity t (p t)=counterDensity t (p t)+1/t^2
    rw [induced_area (he.1.trans_le ht.1)];unfold counterDensity;ring
  have invI:(∫t in ε..1,1/t^2)=1/ε-1:=by
    have de(t:ℝ)(ht:t∈Ioo ε 1):HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t:=by
      have hn:(t:ℝ)≠0:=(he.1.trans ht.1).ne'
      convert (hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) hn using 1 <;>ring
    have c:ContinuousOn (fun x:ℝ=> -1/x) (Icc ε 1):=
      continuousOn_const.div continuousOn_id (fun t ht=>(he.1.trans_le ht.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le c de ic]
    ring
  unfold cutBranch;rw [area,intervalIntegral.integral_add ci ic,invI];ring

theorem regulated_branch_limit {p:ℝ→ℝ}(hp:admissible p):
    Tendsto (cutBranch p) (𝓝[>]0) (𝓝 (branchArea p-1)):=by
  let g:=fun t=>counterDensity t (p t)
  have ci:IntegrableOn g (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact hp.2
  have h:=intervalIntegral.continuousOn_primitive_interval_left ci
  have h0:0∈uIcc (0:ℝ) 1:=left_mem_uIcc
  have T:ContinuousWithinAt (fun e=>∫t in e..1,g t) (Icc (0:ℝ) 1) 0:=by simpa [uIcc_of_le zero_le_one] using h 0 h0
  have L:Tendsto (fun e=>∫t in e..1,g t) (𝓝[>]0) (𝓝 (∫t in (0:ℝ)..1,g t)):=by
    apply T.tendsto.mono_left
    apply nhdsWithin_le_iff.mpr
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht.le,ht'.le⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at L
  have l:=L.sub_const 1
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact (regulated_branch_exact hp ⟨ht,ht'⟩).symm

theorem regulated_optimal_strip {ℓ:ℝ}(lp:0<ℓ):
    Tendsto (fun ε:ℝ=>(cutBranch turnSlope ε+cutBranch turnSlope ε)/optimalDepth ℓ)
      (𝓝[>]0) (𝓝 (-4*widthConstant^2/ℓ)):=by
  have t:=((regulated_branch_limit slope_admissible).add (regulated_branch_limit slope_admissible)).div_const (optimalDepth ℓ)
  have e:(branchArea turnSlope-1+(branchArea turnSlope-1))/optimalDepth ℓ=stripArea (optimalDepth ℓ) turnSlope turnSlope:=by unfold stripArea;congr 1;ring
  rw [e,(exact_strip_min lp).2.2] at t;exact t

#print axioms regulated_branch_limit
#print axioms regulated_optimal_strip
end AdS4CFT3.StripRT
