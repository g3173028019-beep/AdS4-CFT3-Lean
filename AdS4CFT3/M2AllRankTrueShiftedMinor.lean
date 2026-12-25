import AdS4CFT3.M2AllRankPairedMassShift
/-! # Reconstitute the actual shifted hyperbolic Cauchy density determinant
The shift moves one Cauchy node, preserving both exterior square-root
one-particle weights and every determinant sign. Its change is the
bounded pair mask, as a multiplicative identity valid even at collisions
where one cannot divide the two minors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory QuantumGas Matrix
variable {N:ℕ}

theorem shifted_boltz (b t:ℝ):boltz (t+2*b)=boltz t*massLink b (t/2):=by
  unfold boltz massLink;rw [show (t+2*b)/2=t/2+b by ring]
  field_simp [(Real.cosh_pos _).ne']

theorem displaced_Cauchy (b:ℝ)(x:Vec N):
    hyperRatio (fun i=>x i+2*b) x=hyperRatio x x*mirrorMask b x:=by
  unfold hyperRatio mirrorMask
  rw [Fintype.prod_prod_type]
  simp only [add_sub_add_right_eq_sub,show ∀i j,x i+2*b-x j=(x i-x j)+2*b by intros;ring,
    shifted_boltz,Finset.prod_mul_distrib,pairGap];ring

def displacedMatrix (b:ℝ)(x:Vec N):Matrix (Fin N) (Fin N) ℝ:=
  Matrix.of fun i j=>sqrt (weight 1 (x i))*sqrt (weight 1 (x j))/cosh ((x i-x j)/2+b)
def shiftedMinor (b:ℝ)(x:Vec N):ℝ:=(displacedMatrix b x).det
def legs (x:Vec N):Matrix (Fin N) (Fin N) ℝ:=Matrix.diagonal fun i=>sqrt (weight 1 (x i))

theorem original_weighted_matrix (b:ℝ)(x:Vec N):
    displacedMatrix b x=(2:ℝ) • (legs x*hyperMatrix (fun i=>x i+2*b) x*legs x):=by
  ext i j;simp only [displacedMatrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,legs,
    Matrix.diagonal_mul,Matrix.mul_diagonal,hyperMatrix,boltz]
  rw [show (x i+2*b-x j)/2=(x i-x j)/2+b by ring]
  field_simp [(Real.cosh_pos _).ne'] <;>ring

theorem shifted_det_factor (b:ℝ)(x:Vec N):
    shiftedMinor b x=2^N*(legs x).det*hyperRatio (fun i=>x i+2*b) x*(legs x).det:=by
  rw [shiftedMinor,original_weighted_matrix,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,hyperbolic_cauchy]
  simp only [Fintype.card_fin];ring

theorem zero_shift_is_genuine (x:Vec N):shiftedMinor 0 x=minor 1 x:=by
  apply congrArg Matrix.det;ext i j
  simp only [displacedMatrix,Matrix.of_apply,QuantumGas.kernel,Nat.cast_one,mul_one,add_zero]

theorem original_shifted_minor (b:ℝ)(x:Vec N):
    shiftedMinor b x=minor 1 x*mirrorMask b x:=by
  rw [←zero_shift_is_genuine,shifted_det_factor,shifted_det_factor,displaced_Cauchy b]
  simp only [mul_zero,add_zero];ring

#print axioms original_weighted_matrix
#print axioms original_shifted_minor
end AdS4CFT3.M2AllRankOrdered
