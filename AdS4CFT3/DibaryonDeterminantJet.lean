import AdS4CFT3.WrappedD4
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Authentic insertion in one slot of the color determinant. It is the
complex derivative of det(Z+τW) at τ=0 on arbitrary, including singular,
matrices. Gauge covariance follows by differentiating the cap character. -/
noncomputable section
namespace AdS4CFT3.DibaryonDeterminantJet
open ABJM Complex Matrix
open scoped BigOperators ComplexConjugate
def insertion {N:ℕ} (Z W:ColorMatrix N):ℂ:=
  ∑σ:Equiv.Perm (Fin N),((Equiv.Perm.sign σ:ℤ):ℂ)*∑i:Fin N,(∏k∈Finset.univ.erase i,Z (σ k) k)*W (σ i) i
theorem actual {N:ℕ} (Z W:ColorMatrix N):
    HasDerivAt (fun s:ℂ=>(Z+s • W).det) (insertion Z W) 0:=by
  let F (σ:Equiv.Perm (Fin N)) (i:Fin N) (s:ℂ):ℂ:=Z (σ i) i+s*W (σ i) i
  have D (σ:Equiv.Perm (Fin N)) (i:Fin N):HasDerivAt (F σ i) (W (σ i) i) 0:=by
    simpa [F] using ((hasDerivAt_id (0:ℂ)).mul_const (W (σ i) i)).const_add (Z (σ i) i)
  have P (σ:Equiv.Perm (Fin N)):
      HasDerivAt (fun s:ℂ=>∏i,F σ i s) (∑i,(∏k∈Finset.univ.erase i,Z (σ k) k)*W (σ i) i) 0:=by
    simpa [F,smul_eq_mul] using (HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=F σ) (fun i _=>D σ i))
  simp only [Matrix.det_apply',Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,insertion]
  exact HasDerivAt.fun_sum (fun σ _=>(P σ).const_mul _)
def evaluation {N:ℕ} (Z:ColorMatrix N):ColorMatrix N→ₗ[ℂ]ℂ where
  toFun:=insertion Z
  map_add' W V:=by simp [insertion,mul_add,Finset.sum_add_distrib]
  map_smul' c W:=by simp [insertion,Finset.mul_sum,mul_left_comm]
theorem charge {N:ℕ} (p:UN N×UN N) (Z W:ColorMatrix N):
    insertion (bifundamental p Z) (bifundamental p W)=
      p.1.val.det*conj p.2.val.det*insertion Z W:=by
  have G (s:ℂ): (bifundamental p Z+s • bifundamental p W).det=
      p.1.val.det*conj p.2.val.det*(Z+s • W).det:=by
    have h:bifundamental p (Z+s • W)=bifundamental p Z+s • bifundamental p W:=by simp [bifundamental,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
    rw [←h,WrappedD4.determinant_charge]
  have D:=actual (bifundamental p Z) (bifundamental p W)
  rw [funext G] at D
  exact D.unique ((actual Z W).const_mul _)
theorem degree {N:ℕ} (r:ℂ) (Z W:ColorMatrix N):insertion (r • Z) W=r^(N-1)*insertion Z W:=by
  simp only [insertion,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro σ _
  apply Finset.sum_congr rfl;intro i _;ring
theorem scalar (N:ℕ) (w:ℂ):insertion (1:ColorMatrix N) (w • 1)=N*w:=by
  have E (s:ℂ):((1:ColorMatrix N)+s • (w • 1)).det=(1+s*w)^N:=by
    rw [smul_smul,show (1:ColorMatrix N)+(s*w) • 1=(1+s*w) • 1 by rw [add_smul,one_smul],Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]
  have D:=actual (1:ColorMatrix N) (w • 1);rw [funext E] at D
  have L:HasDerivAt (fun s:ℂ=>1+s*w) w 0:=by simpa using ((hasDerivAt_id (0:ℂ)).mul_const w).const_add 1
  exact D.unique (by simpa using L.fun_pow N)
end AdS4CFT3.DibaryonDeterminantJet
#print axioms AdS4CFT3.DibaryonDeterminantJet.actual
#print axioms AdS4CFT3.DibaryonDeterminantJet.charge
#print axioms AdS4CFT3.DibaryonDeterminantJet.scalar
