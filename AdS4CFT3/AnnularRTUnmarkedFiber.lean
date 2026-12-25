import AdS4CFT3.AnnularRTNetworkPeak
import AdS4CFT3.AnnularRTCoareaAssembly

/-!
# Unmarked compact interval theorem for a regular polar slice

An interval joining the two finite rims is accepted with either
orientation and without a preselected peak or through/axis type. If
its own maximal point is on the axis, it pays for both radial arms;
otherwise its scale charge controls both boundary logarithms. This
distinction is deduced from the curve, not required of the input.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem single_interval_bound {p q : FiberEnd} (P : p.height∈Ioo (0:ℝ) 1) (Q : q.height∈Ioo (0:ℝ) 1)
    (C : FiberChain p q) {w : ℝ} (wp : 0<w) (width : |q.scale-p.scale|=2*w) :
    2*optimizedHalf w+1/p.height+1/q.height≤C.mass := by
  obtain ⟨Z⟩ := real_global_peak C (Ioo_subset_Ioc_self P)
  rcases lt_or_eq_of_le Z.range.2 with openTop|touch
  · have A : Z.top.height∈Ioo (0:ℝ) 1 := ⟨Z.range.1,openTop⟩
    obtain ⟨η,sign,J⟩ : ∃η:ℝ,(η=1 ∨ η= -1) ∧ η*(q.scale-p.scale)=2*w := by
      rcases le_or_gt 0 (q.scale-p.scale) with h|h
      · exact ⟨1,Or.inl rfl,by simpa only [one_mul,abs_of_nonneg h] using width⟩
      · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_mul,abs_of_neg h] using width⟩
    have left := Z.L.oriented_bound A Z.leftBound sign (Or.inl (rfl : (1:ℝ)=1))
    have right := Z.R.oriented_bound A Z.rightBound sign (Or.inr (rfl : (-1:ℝ)= -1))
    have e := residual_lower A P
    have f := residual_lower A Q
    have lower := optimized_le_support wp A
    have c := congrArg (fun x=>waistCharge Z.top.height*x) J
    unfold orientedPotential at left right
    unfold residual at e f; unfold supportingAction at lower
    linarith only [left,right,e,f,lower,c,Z.split]
  · have left := Z.L.radial_bound
    have right := Z.R.bilateral_radial
    rw [touch,div_one] at left right
    have rd := (neg_le_abs (1-1/q.height)).trans right
    linarith only [left,rd,optimized_le_caps w,Z.split]

theorem rim_to_axis_cost {p q : FiberEnd} (C : FiberChain p q) (axis : q.height=1) :
    1/p.height-1≤C.mass := by have J:=C.radial_bound; rwa [axis,div_one] at J

theorem axis_to_rim_cost {p q : FiberEnd} (C : FiberChain p q) (axis : p.height=1) :
    1/q.height-1≤C.mass := by
  have J := C.bilateral_radial; rw [axis,div_one] at J
  have V := (neg_le_abs (1-1/q.height)).trans J; linarith

structure FiberComponent where
  startAt : FiberEnd
  endAt : FiberEnd
  path : FiberChain startAt endAt

def FiberComponent.atSide (c : FiberComponent) (b : Bool) := if b then c.endAt else c.startAt

theorem FiberComponent.axis_opposite (c : FiberComponent) (b : Bool) (h : (c.atSide (!b)).height=1) :
    1/(c.atSide b).height-1≤c.path.mass := by
  cases b with
  | false => exact rim_to_axis_cost c.path h
  | true => exact axis_to_rim_cost c.path h

theorem FiberComponent.both_rims (c : FiberComponent) (b : Bool) {p q : FiberEnd}
    (P : p.height∈Ioo (0:ℝ) 1) (Q : q.height∈Ioo (0:ℝ) 1) (L : c.atSide b=p) (R : c.atSide (!b)=q)
    {w : ℝ} (wp : 0<w) (V : q.scale-p.scale=2*w) :
    2*optimizedHalf w+1/p.height+1/q.height≤c.path.mass := by
  have vabs : |q.scale-p.scale|=2*w := by rw [V,abs_of_pos (by linarith only [wp])]
  cases b with
  | false =>
    change c.startAt=p at L; change c.endAt=q at R
    have H := single_interval_bound (C:=c.path) (by rw [L]; exact P) (by rw [R]; exact Q) wp (by rw [L,R]; exact vabs)
    rwa [congrArg FiberEnd.height L,congrArg FiberEnd.height R] at H
  | true =>
    change c.endAt=p at L; change c.startAt=q at R
    have H := single_interval_bound (C:=c.path) (by rw [R]; exact Q) (by rw [L]; exact P) wp (by rw [L,R,abs_sub_comm]; exact vabs)
    rw [congrArg FiberEnd.height R,congrArg FiberEnd.height L] at H; linarith

#print axioms single_interval_bound
#print axioms FiberComponent.both_rims
end AdS4CFT3.AnnularRT
