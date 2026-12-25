import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# The actual invariant scalar-pair Klein-Gordon equation in Euclidean AdS₄

At arbitrary separated depth z,a>0 and tangential Euclidean distance
r>0, the physical chord variable is s=(r²+z²+a²)/(2za)>1. Direct
differentiation and contraction using the Poincaré Laplacian
z²(∂ᵣ²+2∂ᵣ/r+∂z²)−2z∂z give |∇s|²=s²−1, □s=4s.
Consequently an invariant bi-scalar of any mass satisfies the real
radial ODE (s²−1)F''+4sF'−m²L²F=0. This checks the free bulk
equation away from coincidence, not the quantum state or delta source.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def chord (a r z : ℝ) := (r^2+z^2+a^2)/(2*z*a)
def chordR (a r z : ℝ) := r/(z*a)
def chordZ (a r z : ℝ) := (z^2-r^2-a^2)/(2*a*z^2)
def chordRR (a z : ℝ) := 1/(z*a)
def chordZZ (a r z : ℝ) := (r^2+a^2)/(a*z^3)

theorem chord_gt_one {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    1<chord a r z := by
  unfold chord
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_pos_of_pos R,sq_nonneg (z-a)]

theorem chord_r_d (a r z : ℝ) (A : a≠0) (Z : z≠0) :
    HasDerivAt (fun r=>chord a r z) (chordR a r z) r := by
  have H:=(((hasDerivAt_id' r).fun_pow 2).add_const (z^2+a^2)).div_const (2*z*a)
  have E : (fun x=>chord a x z)=(fun x:ℝ=>(x^2+(z^2+a^2))/(2*z*a)) := by
    funext x; unfold chord; ring
  rw [E]; apply H.congr_deriv
  unfold chordR; field_simp [A,Z] <;> ring

theorem chord_z_d (a r z : ℝ) (A : a≠0) (Z : z≠0) :
    HasDerivAt (chord a r) (chordZ a r z) z := by
  have H:=((((hasDerivAt_id' z).fun_pow 2).const_add (r^2)).add_const (a^2)).fun_div
    (((hasDerivAt_id' z).const_mul 2).mul_const a) (mul_ne_zero (mul_ne_zero (by norm_num) Z) A)
  unfold chord chordZ
  apply H.congr_deriv
  field_simp [A,Z] <;> ring

theorem chord_rr_d (a r z : ℝ) :
    HasDerivAt (fun r=>chordR a r z) (chordRR a z) r := by
  unfold chordR chordRR; simpa using (hasDerivAt_id' r).div_const (z*a)

theorem chord_zz_d (a r z : ℝ) (A : a≠0) (Z : z≠0) :
    HasDerivAt (chordZ a r) (chordZZ a r z) z := by
  have D:=hasDerivAt_id' z
  have H:=(((D.fun_pow 2).sub_const (r^2)).sub_const (a^2)).fun_div
    ((D.fun_pow 2).const_mul (2*a)) (mul_ne_zero (mul_ne_zero (by norm_num) A) (pow_ne_zero _ Z))
  unfold chordZ chordZZ
  apply H.congr_deriv
  field_simp [A,Z] <;> ring

theorem chord_gradient_square (a r z : ℝ) (A : a≠0) (Z : z≠0) :
    z^2*((chordR a r z)^2+(chordZ a r z)^2)=chord a r z^2-1 := by
  unfold chord chordR chordZ; field_simp [A,Z] <;> ring

theorem chord_laplacian (a r z : ℝ) (A : a≠0) (R : r≠0) (Z : z≠0) :
    z^2*(chordRR a z+2/r*chordR a r z+chordZZ a r z)-2*z*chordZ a r z=4*chord a r z := by
  unfold chord chordRR chordZZ chordR chordZ; field_simp [A,R,Z] <;> ring

#print axioms chord_gradient_square
#print axioms chord_laplacian
end AdS4CFT3.DistantDiskFLM.ScalarGreen
