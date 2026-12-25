import AdS4CFT3.DiskQESCovariantModularHessian

/-!
# Local stress reconstruction from arbitrary mixed null-cone shapes

The verified mixed modular Hessian is local in boundary angle and
therefore detects even localized negative renormalized stress. For
continuous stress on the true cut, positivity on every continuous
shape direction is exactly pointwise positivity of the cut stress.
Likewise agreement of every diagonal shape Hessian for two states
forces agreement of their full angular stress on that cut. No
quantum null-energy or entropy inequality is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

theorem local_curvature_contAt {T : ℝ×ℝ→ℝ} (C : Continuous T) {b : ℝ→ℝ}
    (B : Continuous b) {φ : ℝ} (P : 0<b φ) :
    ContinuousAt (localCurvature T b) φ := by
  have R : ContinuousAt (fun φ=> (b φ)⁻¹) φ := B.continuousAt.inv₀ P.ne'
  have F : ContinuousAt (fun φ=>T (φ,(b φ)⁻¹)) φ :=
    C.continuousAt.comp (continuousAt_id.prodMk R)
  unfold localCurvature
  exact ((R.pow 5).const_mul (2*π)).mul F

theorem local_curvature_contOn {T : ℝ×ℝ→ℝ} (C : Continuous T) {b : ℝ→ℝ}
    (B : Continuous b) (P : ∀φ∈angleDomain,0<b φ) : ContinuousOn (localCurvature T b) angleDomain :=
  fun φ Q=>(local_curvature_contAt C B (P φ Q)).continuousWithinAt

def angleEnergy (w u : ℝ→ℝ) := ∫φ in -π..π,w φ*(u φ)^2

def angleTent (center radius : ℝ) (φ : ℝ) := max 0 (radius-|φ-center|)

theorem tent_cont (center radius : ℝ) : Continuous (angleTent center radius) := by unfold angleTent; fun_prop

theorem strict_negative_test {w : ℝ→ℝ} (C : ContinuousOn w angleDomain)
    {φ : ℝ} (Q : φ∈angleDomain) (D : ContinuousAt w φ) (N : w φ<0) :
    ∃u : ℝ→ℝ, Continuous u ∧ angleEnergy w u<0 := by
  have V : {x:ℝ | w x<0}∈𝓝 φ := D.eventually (gt_mem_nhds N)
  obtain ⟨d,dp,H⟩:=Metric.mem_nhds_iff.mp V
  let u:=angleTent φ d
  have U : Continuous u:=tent_cont φ d
  refine ⟨u,U,?_⟩
  have J (x : ℝ) : w x*(u x)^2≤0 := by
    by_cases X:x∈Metric.ball φ d
    · exact mul_nonpos_of_nonpos_of_nonneg (H X).le (sq_nonneg _)
    · have E : d≤|x-φ| := by simpa [Metric.mem_ball,Real.dist_eq,not_lt] using X
      have F : u x=0:=max_eq_left (sub_nonpos.mpr E)
      rw [F]; norm_num
  have K : w φ*(u φ)^2<0 := by
    have E : u φ=d:=by unfold u angleTent; simp [dp.le]
    rw [E]; exact mul_neg_of_neg_of_pos N (sq_pos_of_pos dp)
  have L:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun x=>w x*(u x)^2) (g:=fun _=>0) (a:= -π) (b:=π)
    (by linarith only [pi_pos]) (C.mul (U.continuousOn.pow 2)) continuousOn_const
    (fun x _=>J x) ⟨φ,Q,K⟩
  simpa [angleEnergy] using L

theorem positive_weight_iff {w : ℝ→ℝ} (C : ∀φ∈angleDomain,ContinuousAt w φ) :
    (∀u : ℝ→ℝ,Continuous u→0≤angleEnergy w u) ↔ (∀φ∈angleDomain,0≤w φ) := by
  constructor
  · intro H φ Q
    by_contra! N
    obtain ⟨u,U,E⟩:=strict_negative_test (fun x X=>(C x X).continuousWithinAt) Q (C φ Q) N
    exact (not_lt_of_ge (H u U)) E
  · intro H u U
    exact intervalIntegral.integral_nonneg angle_order (fun φ Q=>mul_nonneg (H φ Q) (sq_nonneg _))

theorem hessian_as_energy (T : ℝ×ℝ→ℝ) (b u : ℝ→ℝ) :
    shapeHessian T b u u=angleEnergy (localCurvature T b) u := by
  unfold shapeHessian angleEnergy
  apply intervalIntegral.integral_congr; intro φ _; ring

theorem stress_positivity_iff {T : ℝ×ℝ→ℝ} (C : Continuous T) {b : ℝ→ℝ}
    (B : Continuous b) (P : ∀φ∈angleDomain,0<b φ) :
    (∀u : ℝ→ℝ,Continuous u→0≤shapeHessian T b u u) ↔
    (∀φ∈angleDomain,0≤T (φ,(b φ)⁻¹)) := by
  simp_rw [hessian_as_energy]
  rw [positive_weight_iff (fun φ Q=>local_curvature_contAt C B (P φ Q))]
  constructor
  · intro H φ Q
    have A : 0<2*π*(b φ)⁻¹^5 := by
      have X:=inv_pos.mpr (P φ Q); positivity
    exact nonneg_of_mul_nonneg_right (H φ Q) A
  · intro H φ Q
    have A : 0<2*π*(b φ)⁻¹^5 := by
      have X:=inv_pos.mpr (P φ Q); positivity
    exact mul_nonneg A.le (H φ Q)

theorem hessian_disjoint {T : ℝ×ℝ→ℝ} (b u v : ℝ→ℝ)
    (H : ∀φ∈angleDomain,u φ*v φ=0) : shapeHessian T b u v=0 := by
  unfold shapeHessian
  calc
    _=∫φ in -π..π,(0:ℝ) := by
      apply intervalIntegral.integral_congr; intro φ Q; rw [uIcc_of_le angle_order] at Q
      change localCurvature T b φ*u φ*v φ=0
      rw [mul_assoc,H φ Q,mul_zero]
    _=0 := by simp

theorem all_diagonal_tomography {T W : ℝ×ℝ→ℝ} (C : Continuous T) (D : Continuous W)
    {b : ℝ→ℝ} (B : Continuous b) (P : ∀φ∈angleDomain,0<b φ)
    (H : ∀u : ℝ→ℝ,Continuous u→shapeHessian T b u u=shapeHessian W b u u) :
    ∀φ∈angleDomain,T (φ,(b φ)⁻¹)=W (φ,(b φ)⁻¹) := by
  have C1 : Continuous (fun z=>T z-W z):=C.sub D
  have C2 : Continuous (fun z=>W z-T z):=D.sub C
  have E (u : ℝ→ℝ) (U : Continuous u) :
      shapeHessian (fun z=>T z-W z) b u u=shapeHessian T b u u-shapeHessian W b u u := by
    have A : IntervalIntegrable (fun φ=>localCurvature T b φ*u φ*u φ) volume (-π) π :=
      (((local_curvature_contOn C B P).mul U.continuousOn).mul U.continuousOn).intervalIntegrable_of_Icc angle_order
    have B1 : IntervalIntegrable (fun φ=>localCurvature W b φ*u φ*u φ) volume (-π) π :=
      (((local_curvature_contOn D B P).mul U.continuousOn).mul U.continuousOn).intervalIntegrable_of_Icc angle_order
    unfold shapeHessian
    rw [←intervalIntegral.integral_sub A B1]
    apply intervalIntegral.integral_congr; intro φ _; unfold localCurvature; ring
  have Z (u : ℝ→ℝ) (U : Continuous u) : shapeHessian (fun z=>W z-T z) b u u=0 := by
    have A : IntervalIntegrable (fun φ=>localCurvature T b φ*u φ*u φ) volume (-π) π :=
      (((local_curvature_contOn C B P).mul U.continuousOn).mul U.continuousOn).intervalIntegrable_of_Icc angle_order
    have B1 : IntervalIntegrable (fun φ=>localCurvature W b φ*u φ*u φ) volume (-π) π :=
      (((local_curvature_contOn D B P).mul U.continuousOn).mul U.continuousOn).intervalIntegrable_of_Icc angle_order
    have I : shapeHessian (fun z=>W z-T z) b u u=shapeHessian W b u u-shapeHessian T b u u := by
      unfold shapeHessian
      rw [←intervalIntegral.integral_sub B1 A]
      apply intervalIntegral.integral_congr; intro φ _; unfold localCurvature; ring
    rw [I,←H u U,sub_self]
  have L:=(stress_positivity_iff C1 B P).mp (fun u U=>by rw [E u U,H u U,sub_self])
  have R:=(stress_positivity_iff C2 B P).mp (fun u U=>by rw [Z u U])
  intro φ Q
  exact le_antisymm (sub_nonneg.mp (R φ Q)) (sub_nonneg.mp (L φ Q))

#print axioms stress_positivity_iff
#print axioms all_diagonal_tomography
end AdS4CFT3.DiskQES.ConeModular
