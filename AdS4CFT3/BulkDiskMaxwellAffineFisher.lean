import AdS4CFT3.BulkDiskMaxwellAffineMoments

/-!
# A disk measures a genuine charge gradient even when its central density is zero

Integrate the full Maxwell stress of A_t=−z(a+bx+cy) against the
translated AdS disk Killing boost. The answer is the homogeneous
energy plus 4π²R⁶|∇q|²/(105g₄²). This is exact for the affine
static normalizable mode, not a local-gradient ansatz for an
arbitrary time-dependent state or an all-orders CFT entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine

def localDensity (L g2 R : ℝ) (p : Profile) (x y z ρ θ : ℝ) :=
  let X:=v4 0 (x+ρ*cos θ) (y+ρ*sin θ) z
  sliceVolume L z ρ*tensorA L g2 p X (futureNormal L z) (boost R (v4 0 ρ 0 z))
def wedge (L g2 R : ℝ) (p : Profile) (x y : ℝ) :=
  ∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,∫θ in (0:ℝ)..(2*π),localDensity L g2 R p x y z ρ θ

theorem geometric_density {L z g2 R : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (rp : 0<R)
    (p : Profile) (x y ρ θ : ℝ) :
    localDensity L g2 R p x y z ρ θ=(π/(2*g2*R)*(ρ*(R^2-z^2-ρ^2)))*
      energyD p (x+ρ*cos θ) (y+ρ*sin θ) z := by
  unfold localDensity futureNormal; dsimp only; rw [center_time,static_stress LP Z]; unfold sliceVolume
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  field_simp [LP.ne',Z.ne',g.ne',rp.ne'] <;> ring

theorem transverse_affine {R z : ℝ} (W : 0≤R^2-z^2) (Q S : ℝ) :
    (∫ρ in (0:ℝ)..crossRadius R z,ρ*(R^2-z^2-ρ^2)*(Q^2+(ρ^2/2+z^2)*S))=
      (R^2-z^2)^2/4*Q^2+((R^2-z^2)^2*z^2/4+(R^2-z^2)^3/24)*S := by
  let D:=R^2-z^2
  have I : IntervalIntegrable (fun t:ℝ=>t*(D-t^2)) volume 0 (crossRadius R z) := by apply Continuous.intervalIntegrable; fun_prop
  have J : IntervalIntegrable (fun t:ℝ=>t^3*(D-t^2)) volume 0 (crossRadius R z) := by apply Continuous.intervalIntegrable; fun_prop
  calc _=∫t in (0:ℝ)..crossRadius R z,(Q^2+z^2*S)*(t*(D-t^2))+(S/2)*(t^3*(D-t^2)) := by
         apply intervalIntegral.integral_congr; intro t _; dsimp [D]; ring
       _=_ := by
         rw [intervalIntegral.integral_add (I.const_mul _) (J.const_mul _),intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const_mul,transverse_integral W]
         have T4 : (∫t in (0:ℝ)..crossRadius R z,t^3*(D-t^2))=D^3/12 := transverse_fourth W
         rw [T4]; dsimp [D]; ring

theorem true_energy {L g2 R : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (p : Profile) (x y : ℝ) :
    wedge L g2 R p x y=2*π^2*R^4/(15*g2)*(charge p x y)^2+4*π^2*R^6/(105*g2)*slopeSq p := by
  let C:=π^2/(g2*R)
  let Q:=charge p x y
  let S:=slopeSq p
  let W := fun (z:ℝ)=> (R^2-z^2)^2*z^2/4+(R^2-z^2)^3/24
  have E : wedge L g2 R p x y=∫z in (0:ℝ)..R,C*((Q^2/4)*(R^2-z^2)^2+S*W z) := by
    unfold wedge; apply intervalIntegral.integral_congr_uIoo; intro z Z; rw [uIoo_of_le rp.le] at Z
    have P : 0≤R^2-z^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr Z.2.le) (show 0≤R+z by linarith only [rp,Z.1])]
    calc _=∫ρ in (0:ℝ)..crossRadius R z,C*(ρ*(R^2-z^2-ρ^2)*(Q^2+(ρ^2/2+z^2)*S)) := by
           apply intervalIntegral.integral_congr; intro ρ _
           simp_rw [geometric_density LP Z.1 g rp p x y ρ]; rw [intervalIntegral.integral_const_mul,ring_moment]
           unfold C Q S; ring
         _=_ := by rw [intervalIntegral.integral_const_mul,transverse_affine P]; dsimp [W]; ring
  have H : IntervalIntegrable (fun z:ℝ=>(R^2-z^2)^2) volume 0 R:=by apply Continuous.intervalIntegrable; fun_prop
  have J : IntervalIntegrable W volume 0 R:=by apply Continuous.intervalIntegrable; dsimp [W]; fun_prop
  rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (H.const_mul _) (J.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,flat_ball_moment rp,longitudinal_moment]
  unfold C Q S; field_simp [g.ne',rp.ne'] <;> ring

theorem gradient_only {L g2 R : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (p : Profile) {x y : ℝ}
    (node : charge p x y=0) (gradient : 0<slopeSq p) : 0<wedge L g2 R p x y := by
  rw [true_energy LP g rp,node]; positivity

#print axioms true_energy
#print axioms gradient_only
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
