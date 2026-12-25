import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection

/-! # Actual microscopic ABJM F-term quotient restricts to genuine chiral rows

The original noncommuting matrix quartic superpotential
Tr(A₁B₁A₂B₂−A₁B₂A₂B₁) is written here in chiral order
A₁,A₂,B₁,B₂, equivalently the old interleaved order. The
literal polynomial diagonal substitution kills all matrix
F-term derivatives as polynomial
identities (arbitrary individual diagonal rows, not just
scalar matrices). Consequently it descends from the true
microscopic F-flat quotient and is surjective onto the
diagonal coordinate ring. The gauge-invariant signed subset
is an additional condition; no claim identifies the full
quantum chiral ring with the diagonal quotient. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralDiagonalFtermRestriction
open MvPolynomial Matrix
open D4FluxActualDressedAlternantPieri (Polys)
abbrev Slot (N:ℕ):=Fin 4×Fin N×Fin N
abbrev R (N:ℕ):=MvPolynomial (Slot N) ℂ
abbrev Mat (N:ℕ):=Matrix (Fin N) (Fin N) (R N)
def field (N:ℕ) (a:Fin 4):Mat N:=fun i j=>X (a,i,j)
def grad {N:ℕ} (s:Slot N) (M:Mat N):Mat N:=fun i j=>pderiv s (M i j)
theorem grad_field {N:ℕ} (u a:Fin 4) (i j:Fin N):
    grad (u,i,j) (field N a)=if u=a then Matrix.single i j 1 else 0:=by
  ext x y;by_cases H:u=a <;>by_cases I:i=x <;>by_cases J:j=y <;>
    simp_all [grad,field,pderiv_X,Matrix.single,Pi.single_apply]
theorem grad_mul {N:ℕ} (s:Slot N) (M T:Mat N):
    grad s (M*T)=grad s M*T+M*grad s T:=by
  apply Matrix.ext
  intro i j
  simp [grad,Matrix.mul_apply,pderiv_mul,Finset.sum_add_distrib,mul_comm,add_comm]
theorem grad_trace {N:ℕ} (s:Slot N) (M:Mat N):pderiv s M.trace=(grad s M).trace:=by simp [Matrix.trace,Matrix.diag,grad]
def cyc {N:ℕ} (a b c d:Mat N):R N:=(a*b*c*d).trace
theorem rotate {N:ℕ} (a b c d:Mat N):cyc a b c d=cyc b c d a:=by
  unfold cyc;rw [show a*b*c*d=a*(b*c*d) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
theorem singled {N:ℕ} (i j:Fin N) (a b c:Mat N):cyc (Matrix.single i j 1) a b c=(a*b*c) j i:=by
  unfold cyc;simp only [Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
theorem singled1 {N:ℕ} (i j:Fin N) (a b c:Mat N):cyc a (Matrix.single i j 1) b c=(b*c*a) j i:=by rw [rotate,singled]
theorem singled2 {N:ℕ} (i j:Fin N) (a b c:Mat N):cyc a b (Matrix.single i j 1) c=(c*a*b) j i:=by rw [rotate,singled1]
theorem singled3 {N:ℕ} (i j:Fin N) (a b c:Mat N):cyc a b c (Matrix.single i j 1)=(a*b*c) j i:=by rw [rotate,singled2]
theorem deriv_cyc {N:ℕ} (s:Slot N) (a b c d:Mat N):pderiv s (cyc a b c d)=
    cyc (grad s a) b c d+cyc a (grad s b) c d+cyc a b (grad s c) d+cyc a b c (grad s d):=by
  simp only [cyc,grad_trace,grad_mul,add_mul,Matrix.trace_add] <;> abel
def W (N:ℕ):R N:=let Y:=field N;cyc (Y 0) (Y 2) (Y 1) (Y 3)-cyc (Y 0) (Y 3) (Y 1) (Y 2)
def F (N:ℕ) (a:Fin 4):Mat N:=let Y:=field N;![
  Y 2*Y 1*Y 3-Y 3*Y 1*Y 2,
  Y 3*Y 0*Y 2-Y 2*Y 0*Y 3,
  Y 1*Y 3*Y 0-Y 0*Y 3*Y 1,
  Y 0*Y 2*Y 1-Y 1*Y 2*Y 0] a
theorem cyclic_gradient (N:ℕ) (a:Fin 4) (i j:Fin N):pderiv (a,i,j) (W N)=F N a j i:=by
  have z0 (b c d:Mat N):cyc 0 b c d=0:=by simp [cyc]
  have z1 (b c d:Mat N):cyc b 0 c d=0:=by simp [cyc]
  have z2 (b c d:Mat N):cyc b c 0 d=0:=by simp [cyc]
  have z3 (b c d:Mat N):cyc b c d 0=0:=by simp [cyc]
  fin_cases a <;> simp [W,F,deriv_cyc,grad_field,z0,z1,z2,z3,singled,singled1,singled2,singled3,Matrix.sub_apply]
def ideal (N:ℕ):Ideal (R N):=Ideal.span (Set.range fun u:Slot N=>pderiv u (W N))
abbrev CriticalRing (N:ℕ):=R N⧸ideal N
def Q (N:ℕ) (a:Fin 4):Matrix (Fin N) (Fin N) (CriticalRing N):=(Ideal.Quotient.mk (ideal N)).mapMatrix (field N a)
def diagonalEval (N:ℕ):R N→ₐ[ℂ]Polys N:=
  aeval (fun u:Slot N=>if u.2.1=u.2.2 then X (u.2.1,u.1) else 0)
theorem diagonal_X (N:ℕ) (a:Fin 4) (i j:Fin N):
    diagonalEval N (X (a,i,j))=if i=j then X (i,a) else 0:=by simp [diagonalEval]
def diagonalField (N:ℕ) (a:Fin 4):Matrix (Fin N) (Fin N) (Polys N):=
  diagonal (fun i=>X (i,a))
theorem diagonal_field_map (N:ℕ) (a:Fin 4):
    (diagonalEval N).toRingHom.mapMatrix (field N a)=diagonalField N a:=by
  apply Matrix.ext
  intro i j
  change diagonalEval N (X (a,i,j))=_
  rw [diagonal_X]
  simp [diagonalField,Matrix.diagonal_apply]
theorem diagonal_fields_commute (N:ℕ) (a b:Fin 4):
    Commute (diagonalField N a) (diagonalField N b):=by
  show diagonalField N a*diagonalField N b=diagonalField N b*diagonalField N a
  simp only [diagonalField,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _
theorem actual_triple_reverse (N:ℕ) (a b c:Fin 4):
    (diagonalEval N).toRingHom.mapMatrix (field N a*field N b*field N c)=
      (diagonalEval N).toRingHom.mapMatrix (field N c*field N b*field N a):=by
  simp only [map_mul,diagonal_field_map]
  unfold diagonalField
  simp only [diagonal_mul_diagonal]
  congr 1
  funext i
  ring
theorem diagonal_Fterm_zero (N:ℕ) (a:Fin 4):
    (diagonalEval N).toRingHom.mapMatrix (F N a)=0:=by
  fin_cases a
  · change (diagonalEval N).toRingHom.mapMatrix
      (field N 2*field N 1*field N 3-field N 3*field N 1*field N 2)=0
    rw [map_sub,sub_eq_zero,actual_triple_reverse]
  · change (diagonalEval N).toRingHom.mapMatrix
      (field N 3*field N 0*field N 2-field N 2*field N 0*field N 3)=0
    rw [map_sub,sub_eq_zero,actual_triple_reverse]
  · change (diagonalEval N).toRingHom.mapMatrix
      (field N 1*field N 3*field N 0-field N 0*field N 3*field N 1)=0
    rw [map_sub,sub_eq_zero,actual_triple_reverse]
  · change (diagonalEval N).toRingHom.mapMatrix
      (field N 0*field N 2*field N 1-field N 1*field N 2*field N 0)=0
    rw [map_sub,sub_eq_zero,actual_triple_reverse]
theorem actual_diagonal_critical (N:ℕ):ideal N≤RingHom.ker (diagonalEval N).toRingHom:=by
  apply Ideal.span_le.mpr
  rintro p ⟨⟨a,i,j⟩,rfl⟩
  change diagonalEval N (pderiv (a,i,j) (W N))=0
  rw [cyclic_gradient]
  exact congrArg (fun m:Matrix (Fin N) (Fin N) (Polys N)=>m j i) (diagonal_Fterm_zero N a)
def restrictChiral (N:ℕ):CriticalRing N→ₐ[ℂ]Polys N:=
  Ideal.Quotient.liftₐ (ideal N) (diagonalEval N) (fun x hx=>actual_diagonal_critical N hx)
theorem actual_restrict_Q (N:ℕ) (a:Fin 4):
    (restrictChiral N).toRingHom.mapMatrix (Q N a)=diagonalField N a:=by
  apply Matrix.ext
  intro i j
  exact congrArg (fun M:Matrix (Fin N) (Fin N) (Polys N)=>M i j) (diagonal_field_map N a)
theorem actual_diagonal_surjective (N:ℕ):Function.Surjective (diagonalEval N):=by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a=>exact ⟨C a,by simp [diagonalEval]⟩
  | add p q hp hq=>
    obtain ⟨x,rfl⟩:=hp
    obtain ⟨y,rfl⟩:=hq
    exact ⟨x+y,map_add ..⟩
  | mul_X p i hp=>
    obtain ⟨x,rfl⟩:=hp
    exact ⟨x*X (i.2,i.1,i.1),by rw [map_mul,diagonal_X,if_pos rfl]⟩
theorem actual_quotient_surjective (N:ℕ):Function.Surjective (restrictChiral N):=by
  intro p
  obtain ⟨f,rfl⟩:=actual_diagonal_surjective N p
  exact ⟨Ideal.Quotient.mk _ f,rfl⟩
end AdS4CFT3.D4FluxActualABJMChiralDiagonalFtermRestriction
#print axioms AdS4CFT3.D4FluxActualABJMChiralDiagonalFtermRestriction.actual_diagonal_critical
#print axioms AdS4CFT3.D4FluxActualABJMChiralDiagonalFtermRestriction.actual_quotient_surjective
