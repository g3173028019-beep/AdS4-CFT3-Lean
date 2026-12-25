import AdS4CFT3.D4FluxFlavorKillingCurrentMetric

/-! # Why the sixteen U(4) current directions are physical Killing modes

The previous matrix norm applies to all trial matrices, but only anti-
Hermitian infinitesimal rotations give real compact isometries. Working
in the convention K_A=iA, derive the adjoint identity on the actual
complex coordinates, preservation of the real round metric to first
order, the exact Lie bracket of vector-field matrices, and invariance
of the two-point matrix under a common unitary conjugation. -/
noncomputable section
namespace AdS4CFT3.D4FluxFlavorCurrentLieAlgebra
open Matrix Gravity
open scoped ComplexConjugate
open D4FluxFlavorKillingCurrentMetric (M Vec act herm frobenius physical)
theorem adjoint (A:M) (z w:Vec):herm (act A z) w= -herm z (act A.conjTranspose w) :=by
  simp only [herm,act,map_mul,map_sum,Complex.conj_I,Matrix.conjTranspose_apply,Complex.star_def]
  have l (i:Fin 4): -Complex.I*(∑j,conj (A i j)*conj (z j))*w i=
      ∑j,-Complex.I*(conj (A i j)*conj (z j))*w i:=by rw [Finset.mul_sum,Finset.sum_mul]
  have r (i:Fin 4):conj (z i)*(Complex.I*∑j,conj (A j i)*w j)=
      ∑j,conj (z i)*(Complex.I*(conj (A j i)*w j)):=by simp only [Finset.mul_sum]
  simp only [l,r];rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j _;ring
theorem infinitesimal_isometry (A:M) (H:A.conjTranspose=A) (z w:Vec):
    herm (act A z) w+herm z (act A w)=0:=by rw [adjoint,H,neg_add_cancel]
theorem first_order_length (A:M) (H:A.conjTranspose=A) (z:Vec) (r:ℝ):
    herm (fun i=>z i+(r:ℂ)*act A z i) (fun i=>z i+(r:ℂ)*act A z i)=
      herm z z+(r:ℂ)^2*herm (act A z) (act A z) :=by
  have e (i:Fin 4):conj (z i+(r:ℂ)*act A z i)*(z i+(r:ℂ)*act A z i)=
      conj (z i)*z i+(r:ℂ)*(conj (act A z i)*z i+conj (z i)*act A z i)+(r:ℂ)^2*(conj (act A z i)*act A z i):=by
    simp only [map_add,map_mul,Complex.conj_ofReal];ring
  have d:=infinitesimal_isometry A H z z
  unfold herm at d ⊢;simp only [e,Finset.sum_add_distrib,←Finset.mul_sum]
  linear_combination (r:ℂ)*d
def bracket (A B:M):M:=Complex.I • (A*B-B*A)
theorem composition (A B:M) (z:Vec) (i:Fin 4):
    act A (act B z) i= -∑j,(A*B) i j*z j :=by
  simp only [act,Matrix.mul_apply]
  have e (a:Fin 4):A i a*(Complex.I*∑j,B a j*z j)=Complex.I*∑j,A i a*B a j*z j:=by
    simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  simp_rw [e,←Finset.mul_sum];rw [←mul_assoc,Complex.I_mul_I,neg_one_mul]
  congr 1;rw [Finset.sum_comm];simp only [Finset.sum_mul]
theorem representation (A B:M) (z:Vec) (i:Fin 4):
    act A (act B z) i-act B (act A z) i=act (bracket A B) z i :=by
  rw [composition,composition];unfold bracket act
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Finset.mul_sum]
  rw [←Finset.sum_neg_distrib,←Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _
  linear_combination -((A*B) i j*z j-(B*A) i j*z j)*Complex.I_mul_I
theorem compact_closed (A B:M) (H:A.conjTranspose=A) (J:B.conjTranspose=B):
    (bracket A B).conjTranspose=bracket A B :=by
  rw [bracket,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,H,J]
  ext i j;simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Complex.star_def,Complex.conj_I];ring
def rotate (U A:M):M:=U*A*U.conjTranspose
theorem invariant (U A B:M) (unitary:U.conjTranspose*U=1):
    frobenius (rotate U A) (rotate U B)=frobenius A B :=by
  rw [D4FluxFlavorKillingCurrentMetric.trace_formula,D4FluxFlavorKillingCurrentMetric.trace_formula]
  unfold rotate;rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have a:(U*(A.conjTranspose*U.conjTranspose))*((U*B)*U.conjTranspose)=
      U*((A.conjTranspose*B)*U.conjTranspose):=by
    calc _=U*(A.conjTranspose*((U.conjTranspose*U)*(B*U.conjTranspose))):=by simp only [Matrix.mul_assoc]
         _=_:=by rw [unitary,Matrix.one_mul,Matrix.mul_assoc]
  rw [a,Matrix.trace_mul_comm U,Matrix.mul_assoc _ U.conjTranspose U,unitary,Matrix.mul_one]
theorem covariant_response (G R:ℝ) (k:ℕ) [NeZero k] (U A B:M) (H:U.conjTranspose*U=1):
    physical R G k (rotate U A) (rotate U B)=physical R G k A B :=by
  rw [physical,physical,D4FluxFlavorKillingCurrentMetric.integrated,D4FluxFlavorKillingCurrentMetric.integrated,invariant _ _ _ H]
end AdS4CFT3.D4FluxFlavorCurrentLieAlgebra
#print axioms AdS4CFT3.D4FluxFlavorCurrentLieAlgebra.covariant_response
