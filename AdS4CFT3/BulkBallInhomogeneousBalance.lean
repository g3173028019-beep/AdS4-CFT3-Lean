import AdS4CFT3.BulkBallHalfspaceGauss
import AdS4CFT3.BulkBallFGNormalizable

/-!
# Inhomogeneous boundary/RT/Einstein balance for each off-center disk

The boundary term uses the traceless CFT₃ Brown–York stress with
standard coefficient 3L²/(16πG); the hemisphere uses the actual
tangential Gram variation previously computed. The second fundamental
form vanishes in this time-reflection sector. The result integrates
the full inhomogeneous spatial Hamiltonian component, not just the
homogeneous trace. It requires a C¹ Cartesian current and ordinary
coordinate jets, not a spatial field equation.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity

def metricCurrent (a b R : ℝ) (A B C : Field) (P : Three) : Three :=
  ![Xflux a b R B C (P 0) (P 1) (P 2),Yflux a b R A B (P 0) (P 1) (P 2),Zflux a b R A C (P 0) (P 1) (P 2)]

def diskBoundary (A C : Field) (a b R r φ : ℝ) :=
  3*r*(R^2-r^2)*(A (a+r*cos φ) (b+r*sin φ) 0+C (a+r*cos φ) (b+r*sin φ) 0)
def diskRT (A B C : Field) (a b R θ φ : ℝ) :=
  let P:=location a b R θ φ; let aa:=A (P 0) (P 1) (P 2); let bb:=B (P 0) (P 1) (P 2); let cc:=C (P 0) (P 1) (P 2)
  2*R^3*sin θ*(P 2)*(aa+cc-tran aa bb cc (rad θ φ) (rad θ φ))
def diskConstraint (A B C : Field) (a b R : ℝ) (u : Three) :=
  let P:=location a b (u 0) (u 1) (u 2)
  (u 0)^2*sin (u 1)*(R^2-(u 0)^2)*localDefect A B C (P 0) (P 1) (P 2)

theorem cartesian_current_trace {A B C : Field} (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C)
    (a b R : ℝ) {P : Three} (H : DifferentiableAt ℝ (metricCurrent a b R A B C) P) :
    coordTrace (fderiv ℝ (metricCurrent a b R A B C) P)=
    barrier R (P 0-a) (P 1-b) (P 2)*localDefect A B C (P 0) (P 1) (P 2) := by
  unfold coordTrace; rw [Fin.sum_univ_three,partial_actual H 0,partial_actual H 1,partial_actual H 2]
  have D:=offcenter_divergence I J K a b R (P 0) (P 1) (P 2)
  simpa [metricCurrent,dx,dy,dz,Function.update_of_ne] using D

theorem sphere_barrier (a b R r θ φ : ℝ) : let P:=location a b r θ φ
    barrier R (P 0-a) (P 1-b) (P 2)=R^2-r^2 := by
  dsimp only; simp [location,barrier]
  linear_combination -r^2*(unit_radial θ φ)

theorem metric_volume {A B C : Field} (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C)
    (a b R : ℝ) (H : ContDiff ℝ 1 (metricCurrent a b R A B C)) (u : Three) :
    coordVolume a b (metricCurrent a b R A B C) u=diskConstraint A B C a b R u := by
  unfold coordVolume diskConstraint; rw [cartesian_current_trace I J K _ _ _ (H.differentiable one_ne_zero _),
    sphere_barrier]; ring

theorem actual_plane (a b R r φ : ℝ) (A B C : Field) :
    polarCurrent (metricCurrent a b R A B C) a b r (π/2) φ=diskBoundary A C a b R r φ := by
  calc _=r*(-Zflux a b R A C (a+r*cos φ) (b+r*sin φ) 0) := by
         simp [polarCurrent,flatDot,Fin.sum_univ_succ,mer,rad,location,metricCurrent] <;> ring
       _=_ := by
         rw [boundary_plane]; unfold diskBoundary
         have Q : (a+r*cos φ-a)^2+(b+r*sin φ-b)^2=r^2 := by linear_combination r^2*(sin_sq_add_cos_sq φ)
         linear_combination -3*r*(A (a+r*cos φ) (b+r*sin φ) 0+C (a+r*cos φ) (b+r*sin φ) 0)*Q

theorem actual_cap {R : ℝ} (rp : 0<R) (a b θ φ : ℝ) (A B C : Field) :
    radialCurrent (metricCurrent a b R A B C) a b R θ φ= -diskRT A B C a b R θ φ := by
  have H:=true_face_match (L:=1) (G:=1) rp zero_lt_one a b θ φ A B C
  dsimp only at H
  unfold radialCurrent diskRT metricCurrent
  field_simp [rp.ne'] at H
  linear_combination (R^2/8)*H

theorem unsourced_disk_identity {A B C : Field} (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C)
    (a b : ℝ) {R : ℝ} (rp : 0<R) (H : ContDiff ℝ 1 (metricCurrent a b R A B C)) :
    (∫q in faceBox R 1,diskBoundary A C a b R (q 0) (q 1))-
    (∫q in faceBox R 0,diskRT A B C a b R (q 0) (q 1))=
      ∫u in Icc low (high R),diskConstraint A B C a b R u := by
  have G:=halfball_gauss H a b rp.le
  simp_rw [metric_volume I J K a b R H,actual_plane,actual_cap rp] at G
  rw [integral_neg] at G; linarith only [G]

def boundaryK (L G : ℝ) (A C : Field) (a b R : ℝ) :=
  L^2/(16*G*R)*(∫q in faceBox R 1,diskBoundary A C a b R (q 0) (q 1))
def deltaRT (L G : ℝ) (A B C : Field) (a b R : ℝ) :=
  L^2/(16*G*R)*(∫q in faceBox R 0,diskRT A B C a b R (q 0) (q 1))
def diskDensityK (L : ℝ) (ρ : Field) (a b R : ℝ) :=
  π*L^4/R*∫u in Icc low (high R),
    let P:=location a b (u 0) (u 1) (u 2)
    (u 0)^2*sin (u 1)*(R^2-(u 0)^2)*ρ (P 0) (P 1) (P 2)

theorem offcenter_gravity_balance {L G R : ℝ} (lp : 0<L) (gp : 0<G) (rp : 0<R)
    {A B C : Field} (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C) (a b : ℝ)
    (H : ContDiff ℝ 1 (metricCurrent a b R A B C)) :
    boundaryK L G A C a b R-deltaRT L G A B C a b R=
      diskDensityK L (fun x y z=>localDefect A B C x y z/(16*π*G*L^2)) a b R := by
  unfold boundaryK deltaRT
  rw [←mul_sub,unsourced_disk_identity I J K a b rp H]
  unfold diskDensityK
  have W : (fun u:Three=>
    let P:=location a b (u 0) (u 1) (u 2)
    (u 0)^2*sin (u 1)*(R^2-(u 0)^2)*(localDefect A B C (P 0) (P 1) (P 2)/(16*π*G*L^2)))=
    fun u=>(16*π*G*L^2)⁻¹*diskConstraint A B C a b R u := by funext u; unfold diskConstraint; dsimp; ring
  rw [W,integral_const_mul]
  field_simp [lp.ne',gp.ne',rp.ne',pi_ne_zero] <;> ring

#print axioms offcenter_gravity_balance
end AdS4CFT3.BulkBallGravity
