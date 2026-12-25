import AdS4CFT3.DibaryonWordLift
import Mathlib.LinearAlgebra.Matrix.Trace
/-! The holomorphic finite-rank ABJM F-terms are the derivatives of the
actual quartic matrix trace superpotential, including off-diagonal color
entries. A nonzero overall superpotential normalization is immaterial to
the classical critical ideal. -/
noncomputable section
namespace AdS4CFT3.DibaryonChiralFterms
open MvPolynomial Matrix
open scoped BigOperators
abbrev Slot (N:ℕ):=Fin 4 × Fin N × Fin N
abbrev R (N:ℕ):=MvPolynomial (Slot N) ℂ
abbrev Mat (N:ℕ):=Matrix (Fin N) (Fin N) (R N)
def field (N:ℕ) (a:Fin 4):Mat N:=fun i j=>X (a,i,j)
def grad {N:ℕ} (u:Slot N) (A:Mat N):Mat N:=fun i j=>pderiv u (A i j)
theorem grad_field {N:ℕ} (u a:Fin 4) (i j:Fin N):
    grad (u,i,j) (field N a)=if u=a then Matrix.single i j 1 else 0:=by
  ext k l;by_cases ha:u=a <;> by_cases hi:i=k <;> by_cases hj:j=l <;>
    simp_all [grad,field,pderiv_X,Matrix.single,Pi.single_apply]
theorem grad_mul {N:ℕ} (u:Slot N) (A B:Mat N):
    grad u (A*B)=grad u A*B+A*grad u B:=by
  apply Matrix.ext;intro i j;simp [grad,Matrix.mul_apply,pderiv_mul,Finset.sum_add_distrib,mul_comm,add_comm]
theorem grad_trace {N:ℕ} (u:Slot N) (A:Mat N):pderiv u A.trace=(grad u A).trace:=by
  simp [Matrix.trace,Matrix.diag,grad]
def cyc {N:ℕ} (a b c d:Mat N):R N:=(a*b*c*d).trace
theorem rotate {N:ℕ} (a b c d:Mat N):cyc a b c d=cyc b c d a:=by
  unfold cyc;rw [show a*b*c*d=a*(b*c*d) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
theorem singled {N:ℕ} (i j:Fin N) (a b c:Mat N):
    cyc (Matrix.single i j 1) a b c=(a*b*c) j i:=by
  unfold cyc;simp only [Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
theorem singled1 {N:ℕ} (i j:Fin N) (a b c:Mat N):
    cyc a (Matrix.single i j 1) b c=(b*c*a) j i:=by rw [rotate,singled]
theorem singled2 {N:ℕ} (i j:Fin N) (a b c:Mat N):
    cyc a b (Matrix.single i j 1) c=(c*a*b) j i:=by rw [rotate,singled1]
theorem singled3 {N:ℕ} (i j:Fin N) (a b c:Mat N):
    cyc a b c (Matrix.single i j 1)=(a*b*c) j i:=by rw [rotate,singled2]
theorem deriv_cyc {N:ℕ} (s:Slot N) (a b c d:Mat N):pderiv s (cyc a b c d)=
    cyc (grad s a) b c d+cyc a (grad s b) c d+cyc a b (grad s c) d+cyc a b c (grad s d):=by
  simp only [cyc,grad_trace,grad_mul,add_mul,Matrix.trace_add] <;> abel
/-- Labels are A₁,B₁,A₂,B₂, respectively. -/
def W (N:ℕ):R N:=let Y:=field N;cyc (Y 0) (Y 1) (Y 2) (Y 3)-cyc (Y 0) (Y 3) (Y 2) (Y 1)
def F (N:ℕ) (a:Fin 4):Mat N:=let Y:=field N;![
  Y 1*Y 2*Y 3-Y 3*Y 2*Y 1,
  Y 2*Y 3*Y 0-Y 0*Y 3*Y 2,
  Y 3*Y 0*Y 1-Y 1*Y 0*Y 3,
  Y 0*Y 1*Y 2-Y 2*Y 1*Y 0] a
theorem cyclic_gradient (N:ℕ) (a:Fin 4) (i j:Fin N):pderiv (a,i,j) (W N)=F N a j i:=by
  have z₀ (b c d:Mat N):cyc 0 b c d=0:=by simp [cyc]
  have z₁ (b c d:Mat N):cyc b 0 c d=0:=by simp [cyc]
  have z₂ (b c d:Mat N):cyc b c 0 d=0:=by simp [cyc]
  have z₃ (b c d:Mat N):cyc b c d 0=0:=by simp [cyc]
  fin_cases a <;> simp [W,F,deriv_cyc,grad_field,z₀,z₁,z₂,z₃,singled,singled1,singled2,singled3,Matrix.sub_apply]
def ideal (N:ℕ):Ideal (R N):=Ideal.span (Set.range fun u:Slot N=>pderiv u (W N))
def atScalar {N:ℕ} (z:Fin 4→ℂ):R N→+*ℂ:=eval (fun u:Slot N=>if u.2.1=u.2.2 then z u.1 else 0)
theorem at_field {N:ℕ} (z:Fin 4→ℂ) (i:Fin 4):
    (field N i).map (atScalar z)=(z i) • (1:ABJM.ColorMatrix N):=by
  ext k l;by_cases e:k=l <;> simp [field,atScalar,Matrix.one_apply,e,Matrix.map_apply]
theorem at_F {N:ℕ} (z:Fin 4→ℂ) (a:Fin 4):(F N a).map (atScalar z)=0:=by
  have E (i:Fin 4):(atScalar z).mapMatrix (field N i)=(z i) • (1:ABJM.ColorMatrix N):=at_field z i
  fin_cases a <;> simp [F,←RingHom.mapMatrix_apply,E,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm,mul_left_comm,mul_assoc]
theorem critical {N:ℕ} (z:Fin 4→ℂ):ideal N≤RingHom.ker (atScalar z):=by
  apply Ideal.span_le.mpr;rintro p ⟨⟨a,i,j⟩,rfl⟩;change atScalar z (pderiv (a,i,j) (W N))=0;rw [cyclic_gradient]
  exact congrArg (fun m:ABJM.ColorMatrix N=>m j i) (at_F z a)
end AdS4CFT3.DibaryonChiralFterms
#print axioms AdS4CFT3.DibaryonChiralFterms.cyclic_gradient
#print axioms AdS4CFT3.DibaryonChiralFterms.critical
