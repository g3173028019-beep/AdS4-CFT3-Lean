import AdS4CFT3.StripThermalUV
/-! The two standard RT pairings of two disjoint thermal strips have
one unique transition as their separation is increased, for each pair
of arbitrary positive widths. The proof uses actual RT minima and the
derived UV and thermal extensive limits, rather than an ansatz. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem entropy_small : Tendsto finiteEntropy (𝓝[>]0) atBot:=by
  have C:=StripRT.widthConstant_pos
  have H: -4*StripRT.widthConstant^2< -2*StripRT.widthConstant^2:=by nlinarith
  have ev:=boundary_uv.eventually (eventually_lt_nhds H)
  apply tendsto_atBot.2
  intro M
  have hm:Tendsto (fun w:ℝ=>w*M) (𝓝[>]0) (𝓝 0):=by
    have h:Tendsto (fun w:ℝ=>w*M) (𝓝 0) (𝓝 (0*M)):=tendsto_id.mul_const M
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have em:=hm.eventually (eventually_gt_nhds (show -2*StripRT.widthConstant^2<0 by nlinarith))
  filter_upwards [ev,em,self_mem_nhdsWithin] with w h1 h2 hw
  exact (mul_lt_mul_iff_right₀ (show 0<w from hw)).mp (by
    simpa only [mul_comm w] using h1.trans h2) |>.le

theorem entropy_large : Tendsto finiteEntropy atTop atTop:=by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_gt_atTop (max 1 (M-finiteEntropy 1+1))] with w hw
  have h1:1<w:=(le_max_left _ _).trans_lt hw
  have h2:M-finiteEntropy 1+1<w:=(le_max_right _ _).trans_lt hw
  have H:=entropy_strict (by norm_num : (0:ℝ)<1) (by linarith : 0<w) h1
  linarith

def disconnected (a b:ℝ):ℝ:=finiteEntropy a+finiteEntropy b
def connected (a b d:ℝ):ℝ:=finiteEntropy d+finiteEntropy (a+b+d)
def mutualInfo (a b d:ℝ):ℝ:=disconnected a b-min (disconnected a b) (connected a b d)

theorem connected_mono {a b x y:ℝ}(ha:0<a)(hb:0<b)(hx:0<x)(hy:0<y)(hxy:x<y):
    connected a b x<connected a b y:=by
  have h1:=entropy_strict hx hy hxy
  have h2:=entropy_strict (show 0<a+b+x by positivity) (show 0<a+b+y by positivity)
    (show a+b+x<a+b+y by linarith)
  unfold connected;linarith

theorem connected_continuous {a b:ℝ}(ha:0<a)(hb:0<b):
    ContinuousOn (connected a b) (Ioi 0):=by
  unfold connected
  apply entropy_continuous.add
  apply entropy_continuous.comp (by fun_prop)
  intro d hd
  change 0<a+b+d
  exact add_pos (add_pos ha hb) hd

theorem unique_transition {a b:ℝ}(ha:0<a)(hb:0<b):
    ∃! d:ℝ, 0<d ∧ connected a b d=disconnected a b:=by
  have es:=entropy_small.eventually (eventually_le_atBot (disconnected a b-finiteEntropy (a+b+1)-1))
  have ev:∀ᶠ d:ℝ in 𝓝[>]0,0<d ∧ d<1 ∧ connected a b d<disconnected a b:=by
    filter_upwards [es,self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with d hd d0 d1
    have h:=entropy_strict (show 0<a+b+d from add_pos (add_pos ha hb) d0)
      (show 0<a+b+1 by positivity) (show a+b+d<a+b+1 by linarith)
    refine ⟨d0,d1,?_⟩
    unfold connected;linarith
  obtain ⟨lo,lo0,lo1,loC⟩:=ev.exists
  have el:=entropy_large.eventually (eventually_ge_atTop (disconnected a b-finiteEntropy (a+b)+1))
  have ev2:∀ᶠ d:ℝ in atTop,1<d ∧ disconnected a b<connected a b d:=by
    filter_upwards [el,eventually_gt_atTop (1:ℝ)] with d hd d1
    have dp:0<d:=by linarith
    have h:=entropy_strict (show 0<a+b by positivity) (show 0<a+b+d by positivity) (show a+b<a+b+d by linarith)
    refine ⟨d1,?_⟩
    unfold connected;linarith
  obtain ⟨hi,hi1,hiC⟩:=ev2.exists
  have lhi:lo≤hi:=by linarith
  have cont:ContinuousOn (connected a b) (Icc lo hi):=
    (connected_continuous ha hb).mono (fun d hd=>lo0.trans_le hd.1)
  obtain ⟨d,hd,e⟩:= intermediate_value_Icc lhi cont (show disconnected a b∈Icc (connected a b lo) (connected a b hi) from ⟨loC.le,hiC.le⟩)
  have dp:0<d:=lo0.trans_le hd.1
  refine ⟨d,⟨dp,e⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t d with l|eq|g
  · have H:=connected_mono ha hb ht.1 dp l;rw [ht.2,e] at H;exact (lt_irrefl _ H).elim
  · exact eq
  · have H:=connected_mono ha hb dp ht.1 g;rw [ht.2,e] at H;exact (lt_irrefl _ H).elim

theorem transition_sign {a b d0 d:ℝ}(ha:0<a)(hb:0<b)(h0:0<d0)(hd:0<d)
    (e:connected a b d0=disconnected a b):
    (0<mutualInfo a b d ↔ d<d0) ∧ (mutualInfo a b d=0 ↔ d0≤d):=by
  have L:connected a b d<disconnected a b ↔ d<d0:=by
    rw [←e]
    constructor
    · intro h
      by_contra! k
      rcases eq_or_lt_of_le k with eq|l
      · rw [eq] at h;exact (lt_irrefl _ h).elim
      · exact (not_lt_of_gt (connected_mono ha hb h0 hd l)) h
    · exact connected_mono ha hb hd h0
  unfold mutualInfo
  rcases le_total (disconnected a b) (connected a b d) with h|h
  · rw [min_eq_left h,sub_self]
    have no:¬d<d0:=fun l=>not_lt_of_ge h (L.mpr l)
    simp [no,not_lt.mp no]
  · rw [min_eq_right h,sub_pos,L]
    constructor
    · rfl
    · rw [sub_eq_zero,←not_lt,←L]
      exact ⟨fun eq=>by rw [eq];exact lt_irrefl _,fun hn=>le_antisymm (not_lt.mp hn) h⟩

#print axioms unique_transition
#print axioms transition_sign
end AdS4CFT3.StripThermal
