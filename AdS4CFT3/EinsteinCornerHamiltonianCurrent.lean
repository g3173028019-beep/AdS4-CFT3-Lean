import AdS4CFT3.EinsteinCornerHamiltonian

/-!
# An exact total derivative for the finite-angle corner first law

Differentiating the Legendre density at fixed x (not the original
moving radial endpoint) produces an x-derivative. Its primitive
is the physical shift of that radial chart. Both endpoint values
vanish, including the noncompact end.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.Hamilton

def gSlope (u x : ℝ) := -x^2*weightU u x
def shiftSlope (u x : ℝ) := u*weight u x+u*x*weightX u x

theorem conjugate_jet {u : ℝ} (h : 0<u) (x : ℝ) :
    HasDerivAt (fun v=>conjugate v x) (gSlope u x) u := by
  apply (((weight_jet_u h x).const_mul (x^2)).const_sub 1).congr_deriv
  unfold gSlope; ring

theorem displacement_jet {u : ℝ} (h : 0<u) (x : ℝ) :
    HasDerivAt (displacement u) (shiftSlope u x) x := by
  apply (((hasDerivAt_id' x).const_mul u).fun_mul (weight_jet_x h x)).congr_deriv
  unfold shiftSlope; ring

theorem conjugate_force {u : ℝ} (h : 0<u) (x : ℝ) :
    gSlope u x+shiftSlope u x=pSlope u*halfAngle u x := by
  have P : pSlope u*p u=u*(1+2*u^2) := by
    unfold pSlope p; field_simp [(sqrt_pos.mpr (show 0<1+u^2 by positivity)).ne'] <;> ring
  have D : d u x^2-x^2=1+2*u^2 := by rw [d_sq]; unfold radialSq; ring
  calc
    _ = u*weight u x*(1-x^2/d u x^2) := by unfold gSlope shiftSlope weightU weightX; ring
    _ = u*(d u x^2-x^2)/(radialSq u x*a u x*d u x) := by
      unfold weight; field_simp [(r_pos h x).ne',(a_pos u x).ne',(d_pos u x).ne'] <;> ring
    _ = _ := by rw [D,←P]; unfold halfAngle; ring

theorem weight_bound {u : ℝ} (h : 0<u) (x : ℝ) :
    0<weight u x ∧ weight u x≤2/radialSq u x := by
  have a0:=a_pos u x; have m:=r_pos h x; have d0:=d_pos u x
  have D : d u x≤2*a u x := by
    apply (sq_le_sq₀ d0.le (by positivity)).mp
    have R : u^2≤radialSq u x := le_add_of_nonneg_right (sq_nonneg x)
    rw [d_sq,mul_pow,a_sq]; nlinarith only [R,m]
  unfold weight; refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (mul_pos m a0) m]
  nlinarith only [mul_le_mul_of_nonneg_left D m.le]

theorem slope_bound {u : ℝ} (h : 0<u) (x : ℝ) : |gSlope u x|≤5*u*weight u x := by
  have a0:=a_pos u x; have d0:=d_pos u x; have r:=r_pos h x
  have v:=sq_nonneg x; have A : x^2≤radialSq u x := le_add_of_nonneg_left (sq_nonneg u)
  have a1 : x^2≤a u x^2 := by rw [a_sq]; linarith only [A]
  have d1 : x^2≤d u x^2 := by rw [d_sq]; linarith only [A,sq_nonneg u]
  let j:=x^2/d u x^2; let k:=x^2/radialSq u x; let q:=x^2/a u x^2
  have J : j∈Icc (0:ℝ) 1 := ⟨by unfold j; positivity,(div_le_one (sq_pos_of_pos d0)).mpr d1⟩
  have K : k∈Icc (0:ℝ) 1 := ⟨div_nonneg v r.le,(div_le_one r).mpr A⟩
  have Q : q∈Icc (0:ℝ) 1 := ⟨by unfold q; positivity,(div_le_one (sq_pos_of_pos a0)).mpr a1⟩
  have E : gSlope u x= -u*weight u x*(2*j-2*k-q) := by unfold gSlope weightU j k q; ring
  have B : |2*j-2*k-q|≤5 := abs_le.mpr ⟨by linarith only [J.1,K.2,Q.2],by linarith only [J.2,K.1,Q.1]⟩
  have W:=(weight_bound h x).1
  rw [E,abs_mul,abs_mul,abs_neg,abs_of_pos h,abs_of_pos W]
  nlinarith only [mul_le_mul_of_nonneg_left B (mul_nonneg h.le W.le)]

theorem displacement_zero (u : ℝ) : displacement u 0=0 := by simp [displacement]
theorem displacement_infty {u : ℝ} (h : 0<u) : Tendsto (displacement u) atTop (𝓝 0) := by
  have S:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (2*u)
  rw [mul_zero] at S; apply squeeze_zero' _ _ S
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X; exact mul_nonneg (mul_nonneg h.le X) (weight_bound h x).1.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
    have A : x^2≤radialSq u x := le_add_of_nonneg_left (sq_nonneg u)
    have H:=mul_le_mul_of_nonneg_left (weight_bound h x).2 (mul_nonneg h.le X.le)
    unfold displacement; apply H.trans
    rw [←div_eq_mul_inv,show u*x*(2/radialSq u x)=2*u*x/radialSq u x by ring,div_le_div_iff₀ (r_pos h x) X]
    nlinarith only [mul_le_mul_of_nonneg_left A h.le]

#print axioms conjugate_force
#print axioms displacement_infty
end AdS4CFT3.EinsteinCorner.Hamilton
