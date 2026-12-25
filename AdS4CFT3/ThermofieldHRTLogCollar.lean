import AdS4CFT3.ThermofieldHRTBoundaryClocks

/-!
# Explicit logarithmic throat bound

For a turn r approaching its limiting value let δ=4−(1+α)r³↓0.
On the resolved collar √δ≤s≤s₀ the physical EF time density has a
uniform positive multiple of 1/s as a lower bound. All constants
remain finite for a fixed nonextremal black brane; none is asserted
uniform as α→3. This gives the divergence without an unproved
saddle-point or numerical fit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT
open AdS4CFT3.VaidyaMembrane.Charged

def coreScale (α r : ℝ) := sqrt (distanceToCritical α r)
def bandEdge (ε : ℝ) := sqrt (1-ε)/2
def denBound (α : ℝ) := 4+vEnt α*(maxDepth α)^2
def delayBound (α : ℝ) := 1/(3*denBound α)

theorem turn_energy_bound {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) :
    turnEnergy α r≤vEnt α := by
  rw [←energy_endpoint A]
  apply sqrt_le_sqrt
  exact (radial_strict A S).monotoneOn (Ioo_subset_Icc_self R) ⟨(max_depth_properties A S).1.le,le_rfl⟩ R.2.le

theorem tip_square_bound {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (U : s∈Icc (0:ℝ) 1) :
    tipP α r s≤6*s^2+distanceToCritical α r ∧ tipP α r s≤10 := by
  let h:=1-s^2
  have Q := pow_le_one₀ U.1 U.2 (n:=2)
  have a : 0≤h := sub_nonneg.mpr Q
  have b : h≤1 := sub_le_self _ (sq_nonneg _)
  have d := (delta_positive A S (zero_lt_one.trans R.1).le R.2).le
  have h2:=pow_le_one₀ a b (n:=2)
  have h3:=pow_le_one₀ a b (n:=3)
  have k1 := mul_le_mul_of_nonneg_left (show 1+2*h+3*h^2≤6 by linarith only [b,h2]) (sq_nonneg s)
  have k2 := mul_le_of_le_one_right d h3
  have H : tipP α r s≤6*s^2+distanceToCritical α r := by
    change s^2*(1+2*h+3*h^2)+distanceToCritical α r*h^3≤_
    linarith only [k1,k2]
  have fin : distanceToCritical α r≤4 := sub_le_self _ (mul_nonneg (by linarith only [A]) (pow_nonneg (zero_lt_one.trans R.1).le _))
  exact ⟨H,by linarith only [H,fin,Q]⟩

theorem collar_bound_positive {α : ℝ} (A : 0≤α) (S : α<3) : 0<denBound α ∧ 0<delayBound α := by
  have E := (strict_speed_hierarchy A S).1
  have H : 0<denBound α := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg E.le (sq_nonneg _))
  exact ⟨H,one_div_pos.mpr (mul_pos (by norm_num) H)⟩

theorem branch_den_bound {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (sp : 0≤s) (hi : s<1) : outgoingDen α r s≤denBound α := by
  obtain ⟨Z,P,_⟩ := tip_quantities A S R sp hi
  have K := tip_square_bound A S R ⟨sp,hi.le⟩
  have root : PRoot α r s≤4 := by
    have Q : PRoot α r s^2=tipP α r s := sq_sqrt (ordinary_tip_positive A S R ⟨sp,hi.le⟩).le
    nlinarith only [Q,K.2,P.le]
  have zsmall : depth r s≤maxDepth α := (mul_le_of_le_one_right (zero_lt_one.trans R.1).le (sub_le_self 1 (sq_nonneg s))).trans R.2.le
  exact add_le_add (by simpa only [one_mul] using mul_le_mul hi.le root P.le zero_le_one)
    (mul_le_mul (turn_energy_bound A S R) (pow_le_pow_left₀ Z.le zsmall 2) (sq_nonneg _) (strict_speed_hierarchy A S).1.le)

theorem collar_one_over_s {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (low : coreScale α r≤s) (hi : s<1) : delayBound α/s≤timeElement α r s := by
  have d:=delta_positive A S (zero_lt_one.trans R.1).le R.2
  have sp : 0<s := (sqrt_pos.mpr d).trans_le low
  have δ : distanceToCritical α r≤s^2 := by
    simpa only [coreScale,sq_sqrt d.le] using pow_le_pow_left₀ (sqrt_nonneg _) low 2
  have K := (tip_square_bound A S R ⟨sp.le,hi.le⟩).1
  obtain ⟨_,P,B⟩ := tip_quantities A S R sp.le hi
  have F : PRoot α r s^2=tipP α r s := sq_sqrt (ordinary_tip_positive A S R ⟨sp.le,hi.le⟩).le
  have V : PRoot α r s≤3*s := by
    apply (sq_le_sq₀ P.le (by positivity)).mp
    nlinarith only [F,K,δ,sq_nonneg s]
  have H := mul_le_mul V (branch_den_bound A S R sp.le hi) B.le (by positivity : 0≤3*s)
  have bp := (collar_bound_positive A S).1
  unfold delayBound timeElement
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (mul_pos P B)).mpr
  have pos : 0≤3*denBound α*s := by positivity
  have scaled := mul_le_mul_of_nonneg_right (show 1≤2*r by linarith only [R.1]) pos
  linarith only [H,scaled]

theorem cutoff_contains_collar {ε r : ℝ} (E : ε∈Ioo (0:ℝ) 1) (R : 1<r) :
    0<bandEdge ε ∧ bandEdge ε≤cutoffS ε r := by
  have P := sqrt_pos.mpr (sub_pos.mpr E.2)
  have H : ε/r≤ε := (div_le_iff₀ (zero_lt_one.trans R)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left R.le E.1.le])
  exact ⟨half_pos P,(by change sqrt (1-ε)/2≤sqrt (1-ε/r); have Z:=sqrt_le_sqrt (sub_le_sub_left H 1); linarith)⟩

#print axioms collar_one_over_s
end AdS4CFT3.ThermofieldHRT
