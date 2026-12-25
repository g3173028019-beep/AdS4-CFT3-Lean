import AdS4CFT3.DiskQESAngularBranches

/-!
# Angular Green function for generalized entropy on an AdS₄ disk

The field is anchored at the conformal boundary and regular at the
axis. The continuity and unit radial flux jump are proved, not imposed
as a matching rule. For a quadrupole the whole kernel is rational;
a unit ring source at half depth displaces that ring by −1/27 in
units of 4G/L². The quantum entropy source itself is an external
state-dependent input, not obtained from the classical area.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def green (n s t : ℝ) := -anchorMode n (min s t)*U n (max s t)
def nearFlux (n s t : ℝ) := -anchorFlux n t*U n s
def farFlux (n s t : ℝ) := -anchorMode n s*J n t

theorem reciprocal (n s t : ℝ) : green n s t=green n t s := by unfold green; rw [min_comm,max_comm]
theorem below (n : ℝ) {s t : ℝ} (h : t≤ s) : green n s t= -anchorMode n t*U n s := by
  rw [green,min_eq_right h,max_eq_left h]
theorem above (n : ℝ) {s t : ℝ} (h : s≤t) : green n s t= -anchorMode n s*U n t := by
  rw [green,min_eq_left h,max_eq_right h]

theorem fixed_ends {n s : ℝ} (hn : 1<n) (h : s∈Icc (0:ℝ) 1) : green n s 0=0 ∧ green n s 1=0 := by
  obtain ⟨a,b,_,_⟩:=regulated_anchors hn
  rw [below n h.1,above n h.2,a,b]; simp

theorem green_strictly_negative {n s t : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    green n s t<0 := by
  have l : min s t∈Ioo (0:ℝ) 1 := ⟨lt_min hs.1 ht.1,(min_le_left _ _).trans_lt hs.2⟩
  have r : max s t∈Ico (0:ℝ) 1 := ⟨hs.1.le.trans (le_max_left _ _),max_lt hs.2 ht.2⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (anchored_positive hn l)) (axis_mode_positive hn r)

theorem continuous_at_source (n : ℝ) {s : ℝ} (h : s∈Ioo (0:ℝ) 1) : ContinuousAt (green n s) s := by
  have a : ContinuousAt (fun t:ℝ=>min s t) s := continuousAt_const.min continuousAt_id
  have b : ContinuousAt (fun t:ℝ=>max s t) s := continuousAt_const.max continuousAt_id
  have C : ContinuousAt (anchorMode n) (min s s) := by simpa using (anchor_deriv n h.1.le h.2).continuousAt
  have V : ContinuousAt (U n) (max s s) := by simpa using (UD n h.1.le h.2).continuousAt
  exact ((C.comp a).neg).mul (V.comp b)

theorem below_slope (n : ℝ) {s t : ℝ} (h : t∈Ioo (0:ℝ) 1) (hs : t<s) :
    HasDerivAt (green n s) (-modeSlope n t*U n s) t := by
  apply ((anchor_deriv n h.1.le h.2).neg.mul_const (U n s)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hs] with x hx using below n hx.le

theorem above_slope (n : ℝ) {s t : ℝ} (h : t∈Ioo (0:ℝ) 1) (hs : s<t) :
    HasDerivAt (green n s) (-anchorMode n s*vel n t) t := by
  apply ((UD n h.1.le h.2).const_mul (-anchorMode n s)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx using above n hx.le

theorem radial_flux_below (n : ℝ) {s t : ℝ} (h : t∈Ioo (0:ℝ) 1) (hs : t<s) :
    p t*deriv (green n s) t=nearFlux n s t := by
  rw [(below_slope n h hs).deriv]; unfold nearFlux; rw [←anchor_current n h]; ring

theorem radial_flux_above (n : ℝ) {s t : ℝ} (h : t∈Ioo (0:ℝ) 1) (hs : s<t) :
    p t*deriv (green n s) t=farFlux n s t := by
  rw [(above_slope n h hs).deriv]; unfold farFlux; rw [←current n h.1 h.2,(UD n h.1.le h.2).deriv]; ring

theorem homogeneous_below (n : ℝ) {s t : ℝ} (h : t∈Ioo (0:ℝ) 1) (hs : t<s) :
    HasDerivAt (nearFlux n s) (n^2*w t*green n s t) t := by
  apply ((anchor_equation n h).neg.mul_const (U n s)).congr_deriv
  rw [below n hs.le]; ring

theorem homogeneous_above (n : ℝ) {s t : ℝ} (h : t∈Ioo (0:ℝ) 1) (hs : s<t) :
    HasDerivAt (farFlux n s) (n^2*w t*green n s t) t := by
  apply ((JD n h.1 h.2).const_mul (-anchorMode n s)).congr_deriv
  rw [above n hs.le]; ring

theorem jump {n s : ℝ} (hn : 1<n) (h : s∈Ioo (0:ℝ) 1) : farFlux n s s-nearFlux n s s=1 := by
  have H:=flux_normalized hn h; unfold farFlux nearFlux; linarith only [H]

theorem quadrupole_regular {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : U 2 t=(1-t)*(1+2*t)/(1+t) := by
  unfold U B; rw [show (2:ℝ)/2=1 by norm_num,rpow_one]; unfold ratio; ring

theorem quadrupole_anchor {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : anchorMode 2 t=t^3/(3*(1-t^2)) := by
  have a : (1+t)≠0 := by linarith only [h.1]
  have b : (1-t)≠0 := (sub_pos.mpr h.2).ne'
  have M : U (-2) t=((1+t)/(1-t))*(1-2*t) := by
    unfold U B; rw [show (-2:ℝ)/2= -1 by norm_num,rpow_neg_one]; unfold ratio; rw [inv_div]; ring
  rw [anchorMode,quadrupole_regular h,M,show wr 2=12 by norm_num [wr] ]
  field_simp [a,b,(gap h.1.le h.2).ne'] <;> ring

theorem quadrupole_green {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    green 2 s t= -((min s t)^3/(3*(1-(min s t)^2)))*
      ((1-max s t)*(1+2*max s t)/(1+max s t)) := by
  have l : min s t∈Ioo (0:ℝ) 1 := ⟨lt_min hs.1 ht.1,(min_le_left _ _).trans_lt hs.2⟩
  have r : max s t∈Ioo (0:ℝ) 1 := ⟨hs.1.trans_le (le_max_left _ _),max_lt hs.2 ht.2⟩
  rw [green,quadrupole_anchor l,quadrupole_regular r]

theorem measured_half_depth : green 2 (1/2) (1/2)= -(1/27) := by
  rw [quadrupole_green (by constructor <;> norm_num) (by constructor <;> norm_num)]; norm_num

#print axioms jump
#print axioms measured_half_depth
end AdS4CFT3.DiskQES.Angular
