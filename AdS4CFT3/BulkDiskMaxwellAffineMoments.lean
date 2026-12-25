import AdS4CFT3.BulkDiskMaxwellAffineElectric

/-!
# Spatial moments resolved by a translated disk

Integrating the actual off-center profile gives separately the mean
density, a dipolar first moment (zero) and a positive gradient term.
The latter receives equal contributions from the position dependence
of F_zt and from F_xt,F_yt after the three-dimensional wedge average.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine

def angularPrimitive (Q b c ρ z θ : ℝ) :=
  (Q^2+(ρ^2/2+z^2)*(b^2+c^2))*θ+2*Q*ρ*(b*sin θ-c*cos θ)+
    ρ^2*((b^2-c^2)*sin (2*θ)/4-b*c*cos (2*θ)/2)

theorem angular_primitive_d (Q b c ρ z θ : ℝ) : HasDerivAt (angularPrimitive Q b c ρ z)
    ((Q+ρ*(b*cos θ+c*sin θ))^2+z^2*(b^2+c^2)) θ := by
  have I:=hasDerivAt_id' θ
  have D:=I.const_mul 2
  apply (((I.const_mul (Q^2+(ρ^2/2+z^2)*(b^2+c^2))).fun_add
    ((((hasDerivAt_sin θ).const_mul b).fun_sub ((hasDerivAt_cos θ).const_mul c)).const_mul (2*Q*ρ))).fun_add
    ((((D.sin.const_mul (b^2-c^2)).div_const 4).fun_sub ((D.cos.const_mul (b*c)).div_const 2)).const_mul (ρ^2))).congr_deriv
  rw [cos_two_mul,sin_two_mul]
  linear_combination (norm:=ring_nf) -(ρ^2*c^2)*(sin_sq_add_cos_sq θ)

theorem ring_moment (p : Profile) (x y ρ z : ℝ) :
    (∫θ in (0:ℝ)..2*π,energyD p (x+ρ*cos θ) (y+ρ*sin θ) z)=
      2*π*((charge p x y)^2+(ρ^2/2+z^2)*slopeSq p) := by
  have C : Continuous (fun θ:ℝ=>energyD p (x+ρ*cos θ) (y+ρ*sin θ) z) := by unfold energyD charge; fun_prop
  have D (θ : ℝ) : HasDerivAt (angularPrimitive (charge p x y) p.b p.c ρ z)
      (energyD p (x+ρ*cos θ) (y+ρ*sin θ) z) θ := by
    apply (angular_primitive_d (charge p x y) p.b p.c ρ z θ).congr_deriv; unfold energyD charge slopeSq; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ) (C.intervalIntegrable _ _)]
  unfold angularPrimitive slopeSq; rw [show 2*(2*π)=2*π+2*π by ring,cos_add_two_pi,sin_add_two_pi]; simp; ring

theorem transverse_fourth {D : ℝ} (H : 0≤D) :
    (∫ρ in (0:ℝ)..sqrt D,ρ^3*(D-ρ^2))=D^3/12 := by
  have C : Continuous (fun ρ:ℝ=>ρ^3*(D-ρ^2)) := by fun_prop
  have J (x : ℝ) : HasDerivAt (fun t:ℝ=>D*t^4/4-t^6/6) (x^3*(D-x^2)) x := by
    have I:=hasDerivAt_id' x
    apply ((((I.fun_pow 4).const_mul D).div_const 4).fun_sub ((I.fun_pow 6).div_const 6)).congr_deriv; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>J x) (C.intervalIntegrable _ _)]
  rw [show sqrt D^4=(sqrt D^2)^2 by ring,show sqrt D^6=(sqrt D^2)^3 by ring,sq_sqrt H]; ring

theorem longitudinal_moment (R : ℝ) :
    (∫z in (0:ℝ)..R,((R^2-z^2)^2*z^2/4+(R^2-z^2)^3/24))=4*R^7/105 := by
  have C : Continuous (fun z:ℝ=>(R^2-z^2)^2*z^2/4+(R^2-z^2)^3/24) := by fun_prop
  have P (z : ℝ) : HasDerivAt (fun t:ℝ=>(R^6*t+R^4*t^3-9*R^2*t^5/5+5*t^7/7)/24)
      ((R^2-z^2)^2*z^2/4+(R^2-z^2)^3/24) z := by
    have I:=hasDerivAt_id' z
    apply (((((I.const_mul (R^6)).fun_add ((I.fun_pow 3).const_mul (R^4))).fun_sub
      (((I.fun_pow 5).const_mul (9*R^2)).div_const 5)).fun_add (((I.fun_pow 7).const_mul 5).div_const 7)).div_const 24).congr_deriv; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>P z) (C.intervalIntegrable _ _)]
  ring

#print axioms ring_moment
#print axioms transverse_fourth
#print axioms longitudinal_moment
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
