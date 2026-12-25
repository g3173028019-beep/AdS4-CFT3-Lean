import AdS4CFT3.DiskQESAngularMixedResponseDispatch

/-!
# Actual homogeneous boundary-source mode and weighted anchor estimates
For every positive integer q the standard regular homogeneous
AdS₄ disk Jacobi source response
  v₀(t)=(1+qt)[(1−t)/(1+t)]^(q/2)
has boundary height 1, zero actual axis height and current,
finite true radial weighted derivative energy on (0,1), and
finite angular weighted height energy on the physical axis
strip (1/2,1). No finite angular energy at the conformal
boundary is claimed: the boundary-source mode is not an
anchored normalizable physical trial. These estimates allow
the actual cubic source to be paired with this probe to
read its normalizable coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem positive_anchor_ratio_power_bound {q : ℕ} (Q : 0<q) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1):
    (B (q:ℝ) t)^2≤1-t := by
  have P:0<ratio t:=pos T.1.le T.2
  have X:ratio t≤1-t:=by
    unfold ratio
    apply (div_le_iff₀ (by linarith only [T.1] : 0<1+t)).mpr
    nlinarith only [mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)]
  have Y:ratio t≤1:=X.trans (by linarith only [T.1])
  have N:1≤(q:ℝ):=by exact_mod_cast Q
  unfold B
  rw [←rpow_natCast,←rpow_mul P.le]
  rw [show (q:ℝ)/2*((2:ℕ):ℝ)=(q:ℝ) by norm_num]
  exact (rpow_le_rpow_of_exponent_ge P Y N).trans (by simpa only [rpow_one] using X)

theorem positive_anchor_physical_C2 (q : ℕ):
    MixedModeResponse q (fun _=>0) (U (q:ℝ)) := by
  have J:radialC2 (U (q:ℝ)):=by
    intro t T
    have A:HasDerivAt (U (q:ℝ)) (vel (q:ℝ) t) t:=UD (q:ℝ) T.1.le T.2
    have B0:ContinuousAt (vel (q:ℝ)) t:=by
      have K:ContinuousAt (B (q:ℝ)) t:=(BD (q:ℝ) T.1.le T.2).continuousAt
      unfold vel
      fun_prop (disch:=exact (gap T.1.le T.2).ne')
    have C0:DifferentiableAt ℝ (vel (q:ℝ)) t:=by
      have K:DifferentiableAt ℝ (B (q:ℝ)) t:=(BD (q:ℝ) T.1.le T.2).differentiableAt
      unfold vel
      fun_prop (disch:=exact (gap T.1.le T.2).ne')
    refine ⟨A.differentiableAt,?_⟩
    apply C0.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (UD (q:ℝ) X.1.le X.2).deriv
  refine ⟨J,?_⟩
  intro t T
  simpa [radialWeight,angularWeight,ang,p,w] using jacobi (q:ℝ) T.1 T.2

theorem positive_anchor_bound {q : ℕ} (Q : 0<q) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |U (q:ℝ) t|≤1+(q:ℝ) := by
  have E:=positive_anchor_ratio_power_bound Q T
  have A:0≤B (q:ℝ) t:=by unfold B;exact rpow_nonneg (pos T.1.le T.2).le _
  have L:B (q:ℝ) t≤1:=(sq_le_sq₀ A zero_le_one).mp (E.trans (by nlinarith only [T.1]))
  unfold U
  have C:0≤1+(q:ℝ)*t:=add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) T.1.le)
  rw [abs_mul,abs_of_nonneg A,abs_of_nonneg C]
  have K:1+(q:ℝ)*t≤1+(q:ℝ):=by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sub_nonneg.mpr T.2.le)]
  exact (mul_le_mul L K C zero_le_one).trans_eq (one_mul _)

theorem positive_anchor_radial_energy_bound {q : ℕ} (Q : 0<q) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialWeight t*(deriv (U (q:ℝ)) t)^2≤(q:ℝ)^2*((q:ℝ)+1)^2 := by
  have E:=positive_anchor_ratio_power_bound Q T
  have P:0<1-t^2:=gap T.1.le T.2
  have K:(q:ℝ)+t≤(q:ℝ)+1:=by linarith only [T.2]
  have L:0≤(q:ℝ)+t:=add_nonneg (Nat.cast_nonneg _) T.1.le
  rw [(UD (q:ℝ) T.1.le T.2).deriv]
  calc
    _=(q:ℝ)^2*((q:ℝ)+t)^2*(B (q:ℝ) t)^2/(1-t^2):=by
      unfold radialWeight ang vel
      field_simp [T.1.ne',P.ne'] <;> ring
    _≤(q:ℝ)^2*((q:ℝ)+1)^2*(1-t)/(1-t^2):=by
      apply div_le_div_of_nonneg_right _ P.le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ L (by positivity)).mpr K) (sq_nonneg _)
      · exact E
      · positivity
      · positivity
    _=(q:ℝ)^2*((q:ℝ)+1)^2/(1+t):=by
      field_simp [P.ne',(by linarith only [T.1] : 1+t≠0)]
      ring
    _≤_:=div_le_self (by positivity) (by linarith only [T.1])

theorem positive_anchor_angular_axis_energy_bound {q : ℕ} (Q : 0<q) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (A : 1/2≤t):
    angularWeight t*(U (q:ℝ) t)^2≤4*(1+(q:ℝ))^2 := by
  have E:=positive_anchor_ratio_power_bound Q T
  have P:0<1-t^2:=gap T.1.le T.2
  have K:1+(q:ℝ)*t≤1+(q:ℝ):=by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sub_nonneg.mpr T.2.le)]
  have L:0≤1+(q:ℝ)*t:=add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) T.1.le)
  unfold U angularWeight ang
  rw [mul_pow]
  calc
    _=(B (q:ℝ) t)^2*(1+(q:ℝ)*t)^2/(t^2*(1-t^2)):=by ring
    _≤(1-t)*(1+(q:ℝ))^2/(t^2*(1-t^2)):=by
      apply div_le_div_of_nonneg_right _ (mul_pos (sq_pos_of_pos T.1) P).le
      exact mul_le_mul E ((sq_le_sq₀ L (by positivity)).mpr K) (sq_nonneg _) (sub_nonneg.mpr T.2.le)
    _=(1+(q:ℝ))^2/(t^2*(1+t)):=by
      field_simp [T.1.ne',P.ne',(by linarith only [T.1] : 1+t≠0)]
      ring
    _≤4*(1+(q:ℝ))^2:=by
      apply (div_le_iff₀ (mul_pos (sq_pos_of_pos T.1) (by linarith only [T.1]))).mpr
      have H:(1/2:ℝ)^2≤t^2:=(sq_le_sq₀ (by norm_num) T.1.le).mpr A
      have J:1/4≤t^2*(1+t):=by nlinarith only [H,mul_nonneg (sq_nonneg t) T.1.le]
      nlinarith only [mul_le_mul_of_nonneg_left J (show 0≤4*(1+(q:ℝ))^2 by positivity)]

#print axioms positive_anchor_physical_C2
#print axioms positive_anchor_radial_energy_bound
#print axioms positive_anchor_angular_axis_energy_bound
end AdS4CFT3.DiskQES.Angular
