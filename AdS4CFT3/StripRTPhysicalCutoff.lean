import AdS4CFT3.StripRTEntropy
/-! Physical Poincaré cutoff z=δ, common across all surfaces;
normalization t=z/Z is derived by substitution in the metric integral. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real Filter MeasureTheory Set
open scoped Topology
def physicalCut (Z:ℝ)(p:ℝ→ℝ)(δ:ℝ):ℝ:=
    (∫z in δ..Z,areaDensity z (p (z/Z)))-1/δ

theorem physicalCut_scaling {Z δ:ℝ}(hz:0<Z)(hd:δ∈Ioo 0 Z)(p:ℝ→ℝ):
    physicalCut Z p δ=cutBranch p (δ/Z)/Z:=by
  have eq:(∫z in δ..Z,areaDensity z (p (z/Z)))=
      ∫z in δ..Z,(1/Z^2)*areaDensity (z/Z) (p (z/Z)):=by
    apply intervalIntegral.integral_congr
    intro z ht
    rw [uIcc_of_le hd.2.le] at ht
    have hp:0<z:=hd.1.trans_le ht.1
    change areaDensity z (p (z/Z))= (1/Z^2)*areaDensity (z/Z) (p (z/Z))
    rw [induced_area hp,induced_area (div_pos hp hz)]
    field_simp [hp.ne',hz.ne'] <;> ring
  rw [physicalCut,eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t=>areaDensity t (p t)) hz.ne',
    div_self hz.ne',smul_eq_mul]
  unfold cutBranch
  field_simp [hz.ne',hd.1.ne'] <;> ring

theorem normalized_cutoff_tendsto {Z:ℝ}(hz:0<Z):
    Tendsto (fun δ:ℝ=>δ/Z) (𝓝[>]0) (𝓝[>]0):=by
  change map (fun δ:ℝ=>δ/Z) _ ≤ _
  apply Filter.map_le_iff_le_comap.mpr
  have eq:(fun δ:ℝ=>δ/Z)=(Z⁻¹ * ·):=by funext t;ring
  rw [eq,comap_mulLeft_nhdsGT_zero (inv_pos.mpr hz)]

theorem physicalCut_limit {Z:ℝ}(hz:0<Z){p:ℝ→ℝ}(hp:admissible p):
    Tendsto (physicalCut Z p) (𝓝[>]0) (𝓝 ((branchArea p-1)/Z)):=by
  have l:=((regulated_branch_limit hp).comp (normalized_cutoff_tendsto hz)).div_const Z
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds] with δ hδ hZ
  exact (physicalCut_scaling hz ⟨hδ,hZ⟩ p).symm

theorem physical_strip_limit {w:ℝ}(hw:0<w):
    Tendsto (fun δ=>physicalCut (optimalDepth w) turnSlope δ+
      physicalCut (optimalDepth w) turnSlope δ) (𝓝[>]0) (𝓝 (finiteArea w)):=by
  have h:=physicalCut_limit (exact_strip_min hw).1 slope_admissible
  have l:=h.add h
  have e:(branchArea turnSlope-1)/optimalDepth w+(branchArea turnSlope-1)/optimalDepth w=
    stripArea (optimalDepth w) turnSlope turnSlope:=by unfold stripArea;ring
  rw [e,finiteArea_is_min hw] at l;exact l

/-- Both candidate four-boundary areas have the same 4/δ divergence,
so subtracting it before selecting the minimum leaves the regulated
mutual information unchanged. -/
def regulatedStrip (w δ:ℝ):ℝ :=
  physicalCut (optimalDepth w) turnSlope δ+physicalCut (optimalDepth w) turnSlope δ

def regulatedMI (a b d δ:ℝ):ℝ :=
  regulatedStrip a δ+regulatedStrip b δ-
  min (regulatedStrip a δ+regulatedStrip b δ)
      (regulatedStrip d δ+regulatedStrip (a+b+d) δ)

theorem regulatedMI_limit {a b d:ℝ}(ha:0<a)(hb:0<b)(hd:0<d):
    Tendsto (regulatedMI a b d) (𝓝[>]0) (𝓝 (mutualInfo a b d)):=by
  have D: Tendsto (fun δ=>regulatedStrip a δ+regulatedStrip b δ)
      (𝓝[>]0) (𝓝 (disconnected a b)):=
    (physical_strip_limit ha).add (physical_strip_limit hb)
  have C: Tendsto (fun δ=>regulatedStrip d δ+regulatedStrip (a+b+d) δ)
      (𝓝[>]0) (𝓝 (connected a b d)):=
    (physical_strip_limit hd).add (physical_strip_limit (by positivity : 0<a+b+d))
  exact D.sub (D.min C)

theorem raw_cutoff_cancels (a b d δ:ℝ):
    (regulatedStrip a δ+regulatedStrip b δ+4/δ)-
    min (regulatedStrip a δ+regulatedStrip b δ+4/δ)
        (regulatedStrip d δ+regulatedStrip (a+b+d) δ+4/δ)
    =regulatedMI a b d δ:=by
  unfold regulatedMI
  rw [min_add_add_right]
  ring

#print axioms regulatedMI_limit
#print axioms raw_cutoff_cancels
#print axioms physicalCut_scaling
#print axioms physical_strip_limit
end AdS4CFT3.StripRT
