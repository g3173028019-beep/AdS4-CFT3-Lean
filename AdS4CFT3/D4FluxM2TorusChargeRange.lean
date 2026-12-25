import AdS4CFT3.D4FluxM2TorusSquareCharts
import AdS4CFT3.D4FluxM2TorusMovingWindow
import AdS4CFT3.D4FluxM2TorusChargeGrowth

/-! # The actual classical torus charge family contains a ray

Joining the regularized integrals across the central radius proves
continuity in the supercritical shape modulus. Combined with the
lower bound from the outer equatorial cap this gives every sufficiently
large charge, not just an unbounded subsequence. No monotonicity of the
full Noether integral and no small-torus limiting formula are postulated. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusChargeRange
open Real MeasureTheory Set
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusFoldIntegrability (pivot_inside F_at)
open D4FluxM2TorusMovingWindow (Modulus shell left_cont right_cont)
open D4FluxM2TorusSquareCharts (corrected corrected_cont both_signs both_inside substitute)
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusNoether (J)
open D4FluxM2TorusCanonicalDensities (paired)
open D4FluxM2TorusFiniteCharges (charge)
def clip (t:ℝ):ℝ:=max 0 (min t 1)
theorem clip_cont:Continuous clip:=continuous_const.max (continuous_id.min continuous_const)
theorem clip_in (t:ℝ):clip t∈Icc 0 1:=
  ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
theorem clip_id {t:ℝ} (i:t∈Icc 0 1):clip t=t:=by rw [clip,min_eq_left i.2,max_eq_right i.1]
def half (w C a:ℝ):ℝ:=∫t:ℝ in 0..1,corrected w C a (pivot w-a) (clip t)
theorem unclipped (w C a:ℝ):half w C a=∫t:ℝ in 0..1,corrected w C a (pivot w-a) t :=
  intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    fun _ h=>by rw [clip_id ⟨h.1.le,h.2.le⟩]
theorem split {w C:ℝ} (h:0<w) (W:Window w C):
    charge W J=half w C W.lo-half w C W.hi := by
  have P:=pivot_inside h W
  have q (x:ℝ):x+(pivot w-x)=pivot w:=by ring
  have L:=substitute h (F_at W.low) (fun _ i=>(both_inside h W i).1)
    (fun _ i=>(both_signs h W ⟨i.1.le,i.2.le⟩).1)
  have R:=substitute h (F_at W.high) (fun _ i=>(both_inside h W i).2)
    (fun _ i=>(both_signs h W ⟨i.1.le,i.2.le⟩).2)
  have ji:=(D4FluxM2TorusFiniteCharges.integrable_paired h W).1
  have jl:=ji.mono_set (c:=W.lo) (d:=pivot w) (by rw [uIcc_of_le P.1.le,uIcc_of_le W.gap.le];exact Icc_subset_Icc le_rfl P.2.le)
  have ju:=ji.mono_set (c:=pivot w) (d:=W.hi) (by rw [uIcc_of_le P.2.le,uIcc_of_le W.gap.le];exact Icc_subset_Icc P.1.le le_rfl)
  rw [q] at L R
  rw [charge,←intervalIntegral.integral_add_adjacent_intervals jl ju,unclipped,unclipped,←L,←R,
    intervalIntegral.integral_symm W.hi (pivot w)];ring
def current {w:ℝ} (h:0<w) (c:Modulus w):ℝ:=charge (shell h c) J
theorem left_half {w:ℝ} (h:0<w):Continuous fun c:Modulus w=>half w c (shell h c).lo := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply corrected_cont h (continuous_subtypeVal.comp continuous_fst)
    ((left_cont h).comp continuous_fst) (continuous_const.sub ((left_cont h).comp continuous_fst))
    (clip_cont.comp continuous_snd)
  exact fun p=>(both_signs h (shell h p.1) (clip_in p.2)).1
theorem right_half {w:ℝ} (h:0<w):Continuous fun c:Modulus w=>half w c (shell h c).hi := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply corrected_cont h (continuous_subtypeVal.comp continuous_fst)
    ((right_cont h).comp continuous_fst) (continuous_const.sub ((right_cont h).comp continuous_fst))
    (clip_cont.comp continuous_snd)
  exact fun p=>(both_signs h (shell h p.1) (clip_in p.2)).2
theorem continuous_current {w:ℝ} (h:0<w):Continuous (current h) := by
  have E:current h=fun c:Modulus w=>half w c (shell h c).lo-half w c (shell h c).hi:=
    funext fun c=>split h (shell h c)
  rw [E];exact (left_half h).sub (right_half h)
theorem independent {w C:ℝ} (h:0<w) (U V:Window w C) : charge U J=charge V J := by
  obtain ⟨l,r⟩:=D4FluxM2TorusMovingWindow.unique h U V
  unfold charge;rw [l,r]
theorem large {w:ℝ} (h:0<w) (B:ℝ):∃c:Modulus w,B<current h c := by
  obtain ⟨C,W,H⟩:=D4FluxM2TorusChargeGrowth.unbounded h B
  let c:Modulus w:=⟨C,(W.inside _).mpr (pivot_inside h W)⟩
  exact ⟨c,H.trans_eq (independent h W (shell h c))⟩
theorem ray_from {w:ℝ} (h:0<w) (c:Modulus w) {Q:ℝ} (q:current h c≤Q) :
    ∃d:Modulus w,current h d=Q := by
  obtain ⟨z,Z⟩:=large h Q
  let : PreconnectedSpace (Modulus w):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have H:=isPreconnected_univ.intermediate_value (a:=c) (b:=z) (mem_univ _) (mem_univ _)
    (continuous_current h).continuousOn (show Q∈Icc _ _ from ⟨q,Z.le⟩)
  obtain ⟨d,_,D⟩:=H;exact ⟨d,D⟩
theorem ray {w:ℝ} (h:0<w) {T:ℝ} (pos:0<T) :
    ∃Q₀:ℝ,0<Q₀ ∧ ∀Q≥Q₀,∃c:Modulus w, T*charge (shell h c) J=Q := by
  let c:Modulus w:=⟨shape w (pivot w)+1,by simp⟩
  refine ⟨T*current h c,mul_pos pos (D4FluxM2TorusFiniteCharges.giant h (shell h c)).1,?_⟩
  intro Q H
  have inc:current h c≤Q/T:=(le_div_iff₀ pos).mpr (by linarith only [H])
  obtain ⟨d,D⟩:=ray_from h c inc;refine ⟨d,?_⟩
  change T*current h d=Q;rw [D];field_simp [pos.ne']
end AdS4CFT3.D4FluxM2TorusChargeRange
#print axioms AdS4CFT3.D4FluxM2TorusChargeRange.continuous_current
#print axioms AdS4CFT3.D4FluxM2TorusChargeRange.ray
