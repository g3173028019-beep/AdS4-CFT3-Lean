import AdS4CFT3.BulkDiskMaxwellAffineConstraint
import AdS4CFT3.BulkDiskRNLeadingEntropy

/-!
# The affine Einstein constraint and the integrated RT first-variation density

Evaluate the metric tangent on the actual translated hemisphere.
The q(x,y)² part varies around each circle; the z⁶ spatial-curvature
term has a distinct radial weight. Integrating the local FG area
variation reproduces the two independently measured Maxwell terms.
This is an area-density first-variation identity on the constructed
time-symmetric initial slice, not an all-orders boundary entropy.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine

def fg (p : Profile) (c R x y θ t : ℝ) :=
  let r:=R*sqrt (1-t^2)
  (-c)*(R^4*t^2*(charge p (x+r*cos θ) (y+r*sin θ))^2+R^6*t^4*slopeSq p/6)
def moment (p : Profile) (c R x y : ℝ) := ∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,(1+t^2)*fg p c R x y θ t/2
def lineWeight (A B t : ℝ) := A*(t^2+t^4)/2+B*(t^2/4+t^4/12-t^6/6)

theorem sampled_metric (p : Profile) (c R x y θ t : ℝ) : let r:=R*sqrt (1-t^2)
    t^2*fg p c R x y θ t=backreaction c p (x+r*cos θ) (y+r*sin θ) (R*t) := by
  unfold fg backreaction; ring

theorem genuine_ray (p : Profile) (c R x y θ : ℝ) :
    HasDerivAt (responseArea (fg p c R x y θ)) (responseValue (fg p c R x y θ)) 0 := by
  apply actual_response; unfold fg charge; dsimp; fun_prop

theorem angular_metric {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p : Profile) (c R x y : ℝ) :
    (∫θ in (0:ℝ)..2*π,(1+t^2)*fg p c R x y θ t/2)=
      (-2*π*c)*lineWeight (R^4*(charge p x y)^2) (R^6*slopeSq p) t := by
  let r:=R*sqrt (1-t^2)
  let Q:=fun θ:ℝ=>(charge p (x+r*cos θ) (y+r*sin θ))^2
  have H : (∫θ in (0:ℝ)..2*π,Q θ)=2*π*((charge p x y)^2+r^2/2*slopeSq p) := by
    simpa [Q,energyD] using ring_moment p x y r 0
  let a:= (1+t^2)*(-c)*R^4*t^2/2
  let b:= (1+t^2)*(-c)*R^6*t^4*slopeSq p/12
  have I : IntervalIntegrable Q volume 0 (2*π) := by apply Continuous.intervalIntegrable; unfold Q charge; fun_prop
  have r2 : r^2=R^2*(1-t^2):=by
    dsimp [r]; rw [mul_pow,sq_sqrt (by nlinarith only [sq_lt_sq' (by linarith only [T.1]:-1<t) T.2])]
  calc _=∫θ in (0:ℝ)..2*π,a*Q θ+b := by apply intervalIntegral.integral_congr; intro θ _; dsimp [fg,Q,r,a,b]; ring
       _=_ := by rw [intervalIntegral.integral_add (I.const_mul a) intervalIntegrable_const,intervalIntegral.integral_const_mul,H,
           intervalIntegral.integral_const,r2]; simp only [sub_zero,smul_eq_mul]; unfold a b lineWeight; ring

theorem weight_moment (A B : ℝ) : (∫t in (0:ℝ)..1,lineWeight A B t)=4*A/15+8*B/105 := by
  let F:=fun t:ℝ=>A*(t^3/3+t^5/5)/2+B*(t^3/12+t^5/60-t^7/42)
  have D (t : ℝ) : HasDerivAt F (lineWeight A B t) t := by
    have I:=hasDerivAt_id' t
    have x:=I.fun_pow 3; have y:=I.fun_pow 5; have z:=I.fun_pow 7
    apply (((((x.div_const 3).fun_add (y.div_const 5)).const_mul A).div_const 2).fun_add
      ((((x.div_const 12).fun_add (y.div_const 60)).fun_sub (z.div_const 42)).const_mul B)).congr_deriv
    unfold lineWeight; ring
  have C : Continuous (lineWeight A B):=by unfold lineWeight; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (C.intervalIntegrable _ _)]
  dsimp [F]; ring

theorem metric_bulk_match {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (p : Profile) (x y : ℝ) :
    let c:=π*G/(g2*L^2); (-(L^2/(4*G)))*moment p c R x y=wedge L g2 R p x y := by
  let c:=π*G/(g2*L^2)
  have H : moment p c R x y=(-2*π*c)*(4*(R^4*(charge p x y)^2)/15+8*(R^6*slopeSq p)/105) := by
    rw [←weight_moment,←intervalIntegral.integral_const_mul]; unfold moment
    apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
    exact angular_metric T p c R x y
  change -(L^2/(4*G))*moment p c R x y=_
  rw [H,true_energy LP g rp]; dsimp [c]; field_simp [LP.ne',GP.ne',g.ne'] <;> ring

#print axioms genuine_ray
#print axioms metric_bulk_match
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
