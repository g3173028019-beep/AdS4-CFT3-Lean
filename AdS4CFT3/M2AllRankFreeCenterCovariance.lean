import AdS4CFT3.M2AllRankOrderedColorLoops
/-! # The free center of the actual ordered matrix propagator at every N
Sources are literal Tr(A X_s); the covariance contracts reversed
matrix indices with the original holonomy-dependent contact. Only
on the diagonal is there no eigenvalue dependence. It follows that
Tr X is exactly orthogonal to every traceless entry, at every Cartan
configuration and all ordered sites. This also determines the actual
Gaussian generating function at arbitrary complex polynomial sources. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix M2FIRankTwo.Ordered
variable {N r:ℕ}
abbrev ColorMatrix (N:ℕ):=Matrix (Fin N) (Fin N) ℂ

def unitContact (y:Fin r→Spinor)(s t:Fin r):ℂ:=
  if s < t then flavor (y s) (y t)/2 else if t < s then flavor (y t) (y s)/2 else 0

theorem diagonal_kernel (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(i:Fin N):
    kernel x y s t i i=unitContact y s t:=by
  unfold kernel unitContact;split_ifs <;>simp [neutral_contact]

def matrixPair (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(A B:ColorMatrix N):ℂ:=
  ∑a:Fin N,∑b:Fin N,A b a*B a b*kernel x y s t a b

theorem identity_left (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(B:ColorMatrix N):
    matrixPair x y s t 1 B=B.trace*unitContact y s t:=by
  unfold matrixPair;rw [Matrix.trace,Finset.sum_mul]
  apply sum_congr rfl;intro a _;rw [sum_eq_single a]
  · simp [diagonal_kernel]
  · intro b _ ne;simp [Matrix.one_apply,ne]
  · simp

theorem identity_right (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(A:ColorMatrix N):
    matrixPair x y s t A 1=A.trace*unitContact y s t:=by
  unfold matrixPair;rw [Matrix.trace,Finset.sum_mul]
  apply sum_congr rfl;intro a _;rw [sum_eq_single a]
  · simp [diagonal_kernel]
  · intro b _ ne;simp [Matrix.one_apply,Ne.symm ne]
  · simp

theorem center_two_point (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r):
    matrixPair x y s t 1 1=(N:ℂ)*unitContact y s t:=by
  rw [identity_left];simp

theorem pair_add_left (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(A B C:ColorMatrix N):
    matrixPair x y s t (A+B) C=matrixPair x y s t A C+matrixPair x y s t B C:=by
  simp [matrixPair,Matrix.add_apply,add_mul,sum_add_distrib]

theorem pair_add_right (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(A B C:ColorMatrix N):
    matrixPair x y s t A (B+C)=matrixPair x y s t A B+matrixPair x y s t A C:=by
  simp [matrixPair,Matrix.add_apply,mul_add,add_mul,sum_add_distrib]

theorem pair_scale_left (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(z:ℂ)(A B:ColorMatrix N):
    matrixPair x y s t (z • A) B=z*matrixPair x y s t A B:=by
  simp [matrixPair,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem pair_scale_right (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(z:ℂ)(A B:ColorMatrix N):
    matrixPair x y s t A (z • B)=z*matrixPair x y s t A B:=by
  unfold matrixPair;simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring

def centralPiece (A:ColorMatrix N):ColorMatrix N:=(A.trace/(N:ℂ)) • (1:ColorMatrix N)
def traceless (A:ColorMatrix N):ColorMatrix N:=A-centralPiece A

theorem traceless_is_traceless (h:0<N)(A:ColorMatrix N):(traceless A).trace=0:=by
  have nz:(N:ℂ)≠0:=by exact_mod_cast h.ne'
  simp [traceless,centralPiece,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,nz]

theorem mixed_center_vanishes (h:0<N)(x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(A B:ColorMatrix N):
    matrixPair x y s t (centralPiece A) (traceless B)=0 ∧
    matrixPair x y s t (traceless A) (centralPiece B)=0:=by
  constructor
  · rw [centralPiece,pair_scale_left,identity_left,traceless_is_traceless h,zero_mul,mul_zero]
  · rw [centralPiece,pair_scale_right,identity_right,traceless_is_traceless h,zero_mul,mul_zero]

theorem all_matrix_sources_split (h:0<N)(x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(A B:ColorMatrix N):
    matrixPair x y s t A B=matrixPair x y s t (traceless A) (traceless B)+
      A.trace*B.trace/(N:ℂ)*unitContact y s t:=by
  have split (M:ColorMatrix N):traceless M+centralPiece M=M:=sub_add_cancel _ _
  have nz:(N:ℂ)≠0:=by exact_mod_cast h.ne'
  calc _=matrixPair x y s t (traceless A+centralPiece A) (traceless B+centralPiece B):=by rw [split,split]
       _=_:=by
         rw [pair_add_left,pair_add_right,pair_add_right,(mixed_center_vanishes h x y s t A B).1,
           (mixed_center_vanishes h x y s t A B).2]
         simp only [centralPiece,pair_scale_left,pair_scale_right,center_two_point,add_zero,zero_add]
         field_simp [nz]

variable {I:Type*}[Fintype I]
def gaussianExponent (x:Fin N→ℝ)(y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):ℂ:=
  (∑i:I,∑j:I,z i*z j*matrixPair x y (site i) (site j) (A i) (A j))/2

def freeExponent (y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):ℂ:=
  (∑i:I,∑j:I,z i*z j*((A i).trace*(A j).trace/(N:ℂ)*unitContact y (site i) (site j)))/2

theorem exact_gaussian_exponent (h:0<N)(x:Fin N→ℝ)(y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):
    gaussianExponent x y site A z=freeExponent y site A z+
      gaussianExponent x y site (fun i=>traceless (A i)) z:=by
  unfold gaussianExponent freeExponent
  simp_rw [all_matrix_sources_split h x y _ _ (A _) (A _),mul_add,Finset.sum_add_distrib];ring

theorem exact_generating_factorization (h:0<N)(x:Fin N→ℝ)(y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):
    Complex.exp (gaussianExponent x y site A z)=Complex.exp (freeExponent y site A z)*
      Complex.exp (gaussianExponent x y site (fun i=>traceless (A i)) z):=by
  rw [exact_gaussian_exponent h,Complex.exp_add]

#print axioms mixed_center_vanishes
#print axioms all_matrix_sources_split
#print axioms exact_generating_factorization
end AdS4CFT3.M2AllRankOrdered
