import AdS4CFT3.AnnularRTAngularArea

/-!
# Full nonlinear Einstein corner: wedge pullback and angular charge

For a wedge on a constant-time slice of vacuum AdS₄ the dilatation-
invariant surface is z = ρ h(θ). We compute both genuine tangent
vectors and their nonorthogonal Poincaré Gram determinant. Its angular
Lagrangian has no explicit θ, hence a conserved Beltrami charge on
every regular solution of the angular Euler--Lagrange equation.
Neither the existence of a minimal surface nor a global classification
of every surface anchored on a wedge is an axiom of this calculation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.EinsteinCorner
open AnnularRT

def point (ρ θ h : ℝ) := cylindricalPoint ρ (ρ*h) θ
def alongRay (θ h : ℝ) (ρ : ℝ) := spinTangent ρ θ 1 h 0
def alongAngle (ρ θ v : ℝ) := spinTangent ρ θ 0 (ρ*v) 1

theorem true_ray (θ h ρ : ℝ) :
    VelocityAt (fun x=>point x θ h) (alongRay θ h ρ) ρ := by
  constructor
  · simpa [point,cylindricalPoint,alongRay,spinTangent] using (hasDerivAt_id' ρ).mul_const (cos θ)
  · simpa [point,cylindricalPoint,alongRay,spinTangent] using (hasDerivAt_id' ρ).mul_const (sin θ)
  · simpa [point,cylindricalPoint,alongRay,spinTangent] using (hasDerivAt_id' ρ).mul_const h

theorem true_angle {h : ℝ→ℝ} {θ v : ℝ} (D : HasDerivAt h v θ) (ρ : ℝ) :
    VelocityAt (fun x=>point ρ x (h x)) (alongAngle ρ θ v) θ := by
  constructor
  · simpa [point,cylindricalPoint,alongAngle,spinTangent] using (hasDerivAt_cos θ).const_mul ρ
  · simpa [point,cylindricalPoint,alongAngle,spinTangent] using (hasDerivAt_sin θ).const_mul ρ
  · simpa [point,cylindricalPoint,alongAngle,spinTangent] using D.const_mul ρ

def speed (h v : ℝ) := sqrt (1+h^2+v^2)
def lag (h v : ℝ) := speed h v/h^2
def momentum (h v : ℝ) := v/(h^2*speed h v)
def force (h v : ℝ) := 1/(h*speed h v)-2*speed h v/h^3
def charge (h v : ℝ) := (1+h^2)/(h^2*speed h v)

theorem speed_pos (h v : ℝ) : 0<speed h v := sqrt_pos.mpr (by positivity)
theorem speed_sq (h v : ℝ) : speed h v^2=1+h^2+v^2 := sq_sqrt (by positivity)

theorem pullback {ρ h : ℝ} (R : 0<ρ) (H : 0<h) (θ v : ℝ) :
    areaGram (point ρ θ h) (alongRay θ h ρ) (alongAngle ρ θ v)=lag h v/ρ := by
  unfold areaGram hyperMetric alongRay alongAngle
  simp only [spinning_inner]
  change sqrt (((1*1+ρ^2*0*0+h*h)/(ρ*h)^2)*((0*0+ρ^2*1*1+(ρ*v)*(ρ*v))/(ρ*h)^2)-
    ((1*0+ρ^2*0*1+h*(ρ*v))/(ρ*h)^2)^2)=_
  rw [show (((1*1+ρ^2*0*0+h*h)/(ρ*h)^2)*((0*0+ρ^2*1*1+(ρ*v)*(ρ*v))/(ρ*h)^2)-
        ((1*0+ρ^2*0*1+h*(ρ*v))/(ρ*h)^2)^2)=(lag h v/ρ)^2 by
    unfold lag; simp only [div_pow,speed_sq]; field_simp [R.ne',H.ne']; ring]
  exact sqrt_sq (div_nonneg (div_nonneg (speed_pos _ _).le (sq_nonneg _)) R.le)

theorem joint_variation {h v : ℝ→ℝ} {θ a b : ℝ} (H : HasDerivAt h a θ)
    (V : HasDerivAt v b θ) (P : 0<h θ) :
    HasDerivAt (fun x=>lag (h x) (v x)) (force (h θ) (v θ)*a+momentum (h θ) (v θ)*b) θ := by
  have Q:=((H.fun_pow 2).const_add 1).fun_add (V.fun_pow 2)
  apply ((Q.sqrt (by positivity)).fun_div (H.fun_pow 2) (pow_ne_zero 2 P.ne')).congr_deriv
  unfold force momentum speed; field_simp [P.ne',(speed_pos (h θ) (v θ)).ne'] <;> ring

theorem beltrami {h : ℝ} (P : 0<h) (v : ℝ) :
    lag h v-v*momentum h v=charge h v := by
  unfold lag momentum charge; field_simp [P.ne',(speed_pos h v).ne']
  nlinarith only [speed_sq h v]

theorem transport {h v : ℝ→ℝ} {θ b c : ℝ} (P : 0<h θ)
    (H : HasDerivAt h (v θ) θ) (V : HasDerivAt v b θ)
    (M : HasDerivAt (fun x=>momentum (h x) (v x)) c θ) :
    HasDerivAt (fun x=>charge (h x) (v x)) (v θ*(force (h θ) (v θ)-c)) θ := by
  have D:=(joint_variation H V P).fun_sub (V.fun_mul M)
  apply (D.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [H.continuousAt.preimage_mem_nhds (Ioi_mem_nhds P)] with x X
  exact (beltrami (show 0<h x from X) (v x)).symm

/-- The first integral is actually constant along any regular stationary arc. -/
theorem stationary_charge {h v : ℝ→ℝ} {a b : ℝ}
    (P : ∀x∈Icc a b,0<h x)
    (H : ∀x∈Icc a b,HasDerivAt h (v x) x)
    (V : ∀x∈Icc a b,DifferentiableAt ℝ v x)
    (E : ∀x∈Icc a b,HasDerivAt (fun y=>momentum (h y) (v y)) (force (h x) (v x)) x)
    (ab : a≤b) : charge (h b) (v b)=charge (h a) (v a) := by
  have T : ∀x∈Icc a b,HasDerivAt (fun y=>charge (h y) (v y)) 0 x := by
    intro x X; simpa using transport (P x X) (H x X) (V x X).hasDerivAt (E x X)
  have C : ContinuousOn (fun y=>charge (h y) (v y)) (Icc a b) :=
    fun x X=>(T x X).continuousAt.continuousWithinAt
  have M : MonotoneOn (fun y=>charge (h y) (v y)) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) C
      (fun x X=>(T x (interior_subset X)).hasDerivWithinAt) (fun _ _=>le_rfl)
  have N : AntitoneOn (fun y=>charge (h y) (v y)) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) C
      (fun x X=>(T x (interior_subset X)).hasDerivWithinAt) (fun _ _=>le_rfl)
  exact le_antisymm (N (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
    (M (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)

#print axioms pullback
#print axioms stationary_charge
end AdS4CFT3.EinsteinCorner
