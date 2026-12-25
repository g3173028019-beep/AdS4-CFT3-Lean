import AdS4CFT3.VaidyaMembraneTension

/-!
# Calibrated one-dimensional membrane paths for a homogeneous strip quench

In the translationally invariant sector the area per transverse length
of one endpoint history is ∫E(x')dt. The microscopic EF slab derived
the tension E: it costs at least v_E per time and at least the spatial
displacement, with the latter bound attained at the butterfly slope.
These two inequalities classify the large-scale empty-initial-entropy
strip phases without postulating that all extremal paths are straight.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaMembrane

theorem rest_cost_minimal {v : ℝ} (V : v^2<1) : entanglementSpeed≤membraneTension v := by
  have L := (sixth_power_tension V)
  have R := neutral_vE.2
  have e : 0<entanglementSpeed := tension_positive (show (0:ℝ)^2<1 by norm_num)
  have H : entanglementSpeed^6≤membraneTension v^6 := by
    rw [R,←L]; simpa using mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (sq_nonneg v)) (pow_nonneg (tension_positive V).le 6)
  by_contra X; have W := pow_lt_pow_left₀ (lt_of_not_ge X) (tension_positive V).le (by norm_num : (6:ℕ)≠0)
  exact W.not_ge H

theorem signal_speeds_separated : 0<entanglementSpeed ∧ entanglementSpeed<horizonSpeed ∧ horizonSpeed<1 := by
  have eq := neutral_shock_speed.2.1; have h := neutral_shock_speed.2.2
  have v := neutral_vE.2
  have inv : horizonSpeed^6=(3/4:ℝ)^3 := by rw [show horizonSpeed^6=(horizonSpeed^2)^3 by ring,eq]
  have p : 0<entanglementSpeed := tension_positive (show (0:ℝ)^2<1 by norm_num)
  refine ⟨p,?_,by nlinarith only [h,eq]⟩
  by_contra X; have N := pow_le_pow_left₀ h.le (le_of_not_gt X) 6
  rw [inv,v] at N; norm_num at N

theorem reflected_tension (v : ℝ) : membraneTension (-v)=membraneTension v := by
  simp [membraneTension,criticalDepth,localRate]

structure Worldline (a b : ℝ) where
  position : ℝ→ℝ
  speed : ℝ→ℝ
  ordered : a≤b
  jet : ∀t∈Icc a b,HasDerivAt position (speed t) t
  subluminal : ∀t∈Icc a b,(speed t)^2<1
  velocityIntegral : IntervalIntegrable speed volume a b
  costIntegral : IntervalIntegrable (fun t=>membraneTension (speed t)) volume a b

namespace Worldline
variable {a b : ℝ}

def cost (W : Worldline a b) := ∫t in a..b,membraneTension (W.speed t)

theorem time_calibration (W : Worldline a b) : (b-a)*entanglementSpeed≤W.cost := by
  have H := intervalIntegral.integral_mono_on W.ordered (intervalIntegrable_const (c:=entanglementSpeed)) W.costIntegral
    (fun t T=>rest_cost_minimal (W.subluminal t T))
  simpa only [intervalIntegral.integral_const,smul_eq_mul,cost] using H

theorem spatial_calibration (W : Worldline a b) : |W.position b-W.position a|≤W.cost := by
  have V := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s S=>W.jet s (by simpa only [uIcc_of_le W.ordered] using S)) W.velocityIntegral
  have hi := intervalIntegral.integral_mono_on W.ordered W.velocityIntegral W.costIntegral
    (fun t T=>(le_abs_self _).trans (tension_ge_speed (W.subluminal t T)))
  have lo := intervalIntegral.integral_mono_on W.ordered W.costIntegral.neg W.velocityIntegral
    (fun t T=>(neg_le_neg (tension_ge_speed (W.subluminal t T))).trans (neg_abs_le _))
  simp only [Pi.neg_apply] at lo
  rw [intervalIntegral.integral_neg,V] at lo; rw [V] at hi
  exact abs_le.mpr ⟨lo,hi⟩

def straight (H : a≤b) (x v : ℝ) (V : v^2<1) : Worldline a b where
  position := fun t=>x+(t-a)*v
  speed := fun _=>v
  ordered := H
  jet := fun t _=>by simpa using (((hasDerivAt_id' t).sub_const a).mul_const v).const_add x
  subluminal := fun _ _=>V
  velocityIntegral := intervalIntegrable_const
  costIntegral := intervalIntegrable_const

theorem straight_cost (H : a≤b) (x v : ℝ) (V : v^2<1) :
    (straight H x v V).cost=(b-a)*membraneTension v := by simp [cost,straight,smul_eq_mul]

end Worldline
#print axioms Worldline.spatial_calibration
end AdS4CFT3.VaidyaMembrane
