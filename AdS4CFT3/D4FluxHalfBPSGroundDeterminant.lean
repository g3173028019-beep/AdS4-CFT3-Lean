import AdS4CFT3.D4FluxHalfBPSSlaterSpectrum
import AdS4CFT3.D4FluxHalfBPSRadialJacobian
import Mathlib.LinearAlgebra.Vandermonde

/-! # The filled radial Fermi sea reproduces the *biunitary* gauge measure

At the bottom of the N-fermion sea one occupies Laguerre orbitals
0,...,N−1. Their evaluation determinant factors into a triangular
coefficient matrix and the squared-radius Vandermonde. Multiplying
the ordinary radial oscillator probability density by ∏rᵢ then gives
the gauge-orbit Jacobian times its Gaussian. This links the Slater
model to an actual independent gauge-reduction determinant; the two
dots are not simply definitions of identical state counts. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSGroundDeterminant
open Matrix
open D4FluxHalfBPSRadialLaguerre (coeff poly wave gaussian)
open D4FluxHalfBPSSlaterSpectrum (slater mat)
open D4FluxHalfBPSRadialJacobian (Pair density jac)
def triangular (N:ℕ):Matrix (Fin N) (Fin N) ℝ:=fun i j=>coeff i.val j.val
def factors (N:ℕ):ℝ:=∏i:Fin N,(-1:ℝ)^i.val/i.val.factorial
def vand {N:ℕ} (r:Fin N→ℝ):ℝ:=∏i:Fin N,∏j∈Finset.Ioi i,((r j)^2-(r i)^2)
def polynomials {N:ℕ} (r:Fin N→ℝ):Matrix (Fin N) (Fin N) ℝ:=fun i j=>(poly i.val).eval ((r j)^2)
theorem lower (N:ℕ):(triangular N).IsLowerTriangular := by
  intro i j H;apply D4FluxHalfBPSRadialLaguerre.cutoff;exact H
theorem det_triangular (N:ℕ):(triangular N).det=factors N := by
  rw [Matrix.det_of_isLowerTriangular _ (lower N)];unfold factors;apply Finset.prod_congr rfl;intro i _
  simp [triangular,coeff]
theorem factor_nonzero (N:ℕ):factors N≠0 := by
  unfold factors;apply Finset.prod_ne_zero_iff.mpr;intro i _
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero i.val)
theorem degree_bound (n:ℕ):(poly n).natDegree≤n:=by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr;intro j H
  rw [D4FluxHalfBPSRadialLaguerre.coefficients,D4FluxHalfBPSRadialLaguerre.cutoff n j H]
theorem factorization {N:ℕ} (r:Fin N→ℝ):
    polynomials r=triangular N*(Matrix.vandermonde fun j=>(r j)^2)ᵀ := by
  ext i j
  rw [Matrix.mul_apply];simp only [polynomials,triangular,transpose_apply,Matrix.vandermonde_apply]
  rw [Polynomial.eval_eq_sum_range' ((degree_bound i.val).trans_lt i.isLt),←Fin.sum_univ_eq_sum_range]
  simp [D4FluxHalfBPSRadialLaguerre.coefficients]
theorem polynomial_det {N:ℕ} (r:Fin N→ℝ):(polynomials r).det=factors N*vand r := by
  rw [factorization,Matrix.det_mul,Matrix.det_transpose,det_triangular,Matrix.det_vandermonde];rfl
theorem ground {N:ℕ} (r:Fin N→ℝ):
    slater (fun i:Fin N=>i.val) r=(∏i:Fin N,gaussian ((r i)^2))*factors N*vand r := by
  have E:mat (fun i:Fin N=>i.val) r=
    Matrix.of (fun i j=>gaussian ((r j)^2)*polynomials r i j):=rfl
  rw [slater,E,Matrix.det_mul_row,polynomial_det];ring
def orderedPair (N:ℕ):(Σ i:Fin N,{j:Fin N // i<j})≃Pair N where
  toFun x:=⟨(x.fst,x.snd.val),x.snd.property⟩
  invFun p:=⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv x:=by cases x with |mk a b=>rfl
  right_inv p:=by cases p with |mk x h=>rfl
theorem pair_product {N:ℕ} (r:Fin N→ℝ):vand r=∏p:Pair N,((r p.val.2)^2-(r p.val.1)^2) := by
  rw [←Equiv.prod_comp (orderedPair N) (fun p:Pair N=>(r p.val.2)^2-(r p.val.1)^2),Fintype.prod_sigma]
  unfold vand;apply Finset.prod_congr rfl;intro i _
  exact Finset.prod_subtype (Finset.Ioi i) (fun _=>Finset.mem_Ioi) _
theorem probability {N:ℕ} (r:Fin N→ℝ):
    (∏i,r i)*(slater (fun i:Fin N=>i.val) r)^2=
    (jac r).det*((∏i:Fin N,gaussian ((r i)^2))^2*(factors N)^2) := by
  rw [ground,D4FluxHalfBPSRadialJacobian.gauge_volume,density,pair_product,Finset.prod_pow Finset.univ 2 (fun p:Pair N=>((r p.val.2)^2-(r p.val.1)^2))];ring
theorem nowhere_zero_on_chamber {N:ℕ} (r:Fin N→ℝ) (P:∀i,0<r i) (J:Function.Injective r):
    slater (fun i:Fin N=>i.val) r≠0 := by
  have R:=(D4FluxHalfBPSRadialJacobian.regular r P).mpr J
  have G:(∏i:Fin N,gaussian ((r i)^2))≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>(Real.exp_pos _).ne')
  have F:=factor_nonzero N;intro z
  have E:=probability r;rw [z,zero_pow (by decide : 2≠0),mul_zero] at E
  exact (mul_ne_zero R (mul_ne_zero (pow_ne_zero _ G) (pow_ne_zero _ F))) E.symm
end AdS4CFT3.D4FluxHalfBPSGroundDeterminant
#print axioms AdS4CFT3.D4FluxHalfBPSGroundDeterminant.probability
