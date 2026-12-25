import AdS4CFT3.DistantDiskFLMDiracDifferential

/-!
# Complementary radial boundary data for the massless Dirac image

With Γ_z²=1 the reflecting massless AdS₄ Green function uses
S(X−Y)−S(X−Y*)Γ_z. This is not the scalar Dirichlet difference:
the image has a Clifford projector. At the first boundary point
its left components lie in P_+; at the second point its right
components lie in P_−. The opposite choice is obtained by
reversing the image sign. These are separated correlator boundary
conditions in the massless conformal chart.
-/
noncomputable section
open Real Complex Matrix
open scoped BigOperators
namespace AdS4CFT3.DistantDiskFLM.DiracImage

abbrev W:=Fin 3→ℝ
def diff (r : W) (z a σ : ℝ) : V := ![z-σ*a,r 0,r 1,r 2]
def flip (X : V) : V := fun i=>if i=0 then -X i else X i
def image (r : W) (z a : ℝ) : M := principal (diff r z a 1)-principal (diff r z a (-1))*gamma 0

theorem reflection_norm (X : V) : normSq (flip X)=normSq X := by
  simp [normSq,flip,Fin.sum_univ_four]

theorem reflection_slash (X : V) : slash (flip X)*gamma 0= -(gamma 0*slash X) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [slash,flip,gamma,perm,phase,Fin.sum_univ_four,Matrix.mul_apply] <;> ring

theorem reflection_principal (X : V) : principal (flip X)*gamma 0= -(gamma 0*principal X) := by
  rw [principal_normalized,principal_normalized,reflection_norm,smul_mul_assoc,mul_smul_comm,reflection_slash,smul_neg]

theorem flipped_source (r : W) (a : ℝ) : diff r 0 a (-1)=flip (diff r 0 a 1) := by
  funext i; fin_cases i <;> simp [diff,flip]

theorem first_boundary (r : W) (a : ℝ) :
    image r 0 a=((1:M)+gamma 0)*principal (diff r 0 a 1) := by
  unfold image; rw [flipped_source,reflection_principal,add_mul,Matrix.one_mul,sub_neg_eq_add]

theorem second_boundary (r : W) (z : ℝ) :
    image r z 0=principal (diff r z 0 1)*((1:M)-gamma 0) := by
  unfold image
  have E : diff r z 0 (-1)=diff r z 0 1 := by simp [diff]
  rw [E,mul_sub,Matrix.mul_one]

theorem true_left_projector (r : W) (a : ℝ) : gamma 0*image r 0 a=image r 0 a := by
  rw [first_boundary,←mul_assoc,mul_add,Matrix.mul_one,gamma_square 0,add_comm]

theorem true_right_projector (r : W) (z : ℝ) : image r z 0*gamma 0= -image r z 0 := by
  rw [second_boundary,mul_assoc,sub_mul,Matrix.one_mul,gamma_square 0]; noncomm_ring

theorem project_left (r : W) (a : ℝ) : radialP 1*image r 0 a=image r 0 a := by
  unfold radialP
  simp only [Complex.ofReal_one,one_smul,smul_mul_assoc,add_mul,Matrix.one_mul,true_left_projector,←two_smul]
  ext i j; simp [Matrix.smul_apply]; ring

theorem project_right (r : W) (z : ℝ) : image r z 0*radialP (-1)=image r z 0 := by
  have P : radialP (-1)=(1/2:ℂ) • ((1:M)-gamma 0) := by unfold radialP; simp [sub_eq_add_neg]
  have H : image r z 0*((1:M)-gamma 0)=(2:ℂ) • image r z 0 := by
    rw [mul_sub,Matrix.mul_one,true_right_projector,sub_neg_eq_add,two_smul]
  rw [P,mul_smul_comm,H,smul_smul]; norm_num

#print axioms reflection_principal
#print axioms project_left
#print axioms project_right
end AdS4CFT3.DistantDiskFLM.DiracImage
