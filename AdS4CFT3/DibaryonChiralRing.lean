import AdS4CFT3.DibaryonChiralFterms
import AdS4CFT3.DibaryonExcitedMatch
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Roots
/-! Holomorphic determinant open-string representatives in the actual
finite-N critical ring of the ABJM quartic superpotential. The F-terms
commute the two pairs A₂B₁ and A₂B₂, although the matrices do not
commute prior to quotienting. Independence is tested on true F-flat
matrices and survives taking the ideal quotient. -/
noncomputable section
namespace AdS4CFT3.DibaryonChiralRing
open DibaryonChiralFterms MvPolynomial Matrix Complex
open scoped BigOperators Polynomial
abbrev Ring (N:ℕ):=R N ⧸ ideal N
def q (N:ℕ):R N→+*Ring N:=Ideal.Quotient.mk _
def atPoint {N:ℕ} (z:Fin 4→ℂ):Ring N→ₐ[ℂ]ℂ:=
  Ideal.Quotient.liftₐ (ideal N) (aeval fun u:Slot N=>if u.2.1=u.2.2 then z u.1 else 0) (fun a ha=>critical z ha)
theorem lift_eval {N:ℕ} (z:Fin 4→ℂ) (p:R N):atPoint z (q N p)=atScalar z p:=rfl
def Q (N:ℕ) (a:Fin 4):Matrix (Fin N) (Fin N) (Ring N):=(q N).mapMatrix (field N a)
theorem fterm (N:ℕ) (a:Fin 4):(q N).mapMatrix (F N a)=0:=by
  apply Matrix.ext;intro i j;change Ideal.Quotient.mk (ideal N) (F N a i j)=0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [←cyclic_gradient];exact Ideal.subset_span ⟨(a,j,i),rfl⟩
theorem commute (N:ℕ):Commute (Q N 2*Q N 1) (Q N 2*Q N 3):=by
  have E:=fterm N 0
  change (q N).mapMatrix (field N 1*field N 2*field N 3-field N 3*field N 2*field N 1)=0 at E
  rw [map_sub,map_mul,map_mul,map_mul,map_mul,sub_eq_zero] at E
  change (Q N 2*Q N 1)*(Q N 2*Q N 3)=(Q N 2*Q N 3)*(Q N 2*Q N 1)
  have H:Q N 1*Q N 2*Q N 3=Q N 3*Q N 2*Q N 1:=E
  calc _=Q N 2*(Q N 1*Q N 2*Q N 3):=by simp [Matrix.mul_assoc]
       _=Q N 2*(Q N 3*Q N 2*Q N 1):=by rw [H]
       _=_:=by simp [Matrix.mul_assoc]
def cap {K:Type*} [CommRing K] {N:ℕ} (Z A:Matrix (Fin N) (Fin N) K):K:=
  ∑σ:Equiv.Perm (Fin N),((Equiv.Perm.sign σ:ℤ):K)*∑i:Fin N,(∏k∈Finset.univ.erase i,Z (σ k) k)*A (σ i) i
theorem cap_map {K L:Type*} [CommRing K] [CommRing L] {N:ℕ} (f:K→+*L) (Z A:Matrix (Fin N) (Fin N) K):
    f (cap Z A)=cap (f.mapMatrix Z) (f.mapMatrix A):=by simp [cap,RingHom.mapMatrix_apply,Matrix.map_apply]
def word {K:Type*} [_root_.Ring K] {N:ℕ} (Y:Fin 4→Matrix (Fin N) (Fin N) K) (a b:ℕ):Matrix (Fin N) (Fin N) K:=
  (Y 2*Y 1)^a*(Y 2*Y 3)^b*Y 2
def operator (N a b:ℕ):Ring N:=cap (Q N 0) (word (Q N) a b)
theorem ordered_swap (N a b:ℕ):word (Q N) a b=(Q N 2*Q N 3)^b*(Q N 2*Q N 1)^a*Q N 2:=by
  rw [word,((commute N).pow_pow a b).eq]
theorem col (N:ℕ) (z:Fin 4→ℂ) (i:Fin 4):(atPoint (N:=N) z).toRingHom.mapMatrix (Q N i)=(z i) • (1:ABJM.ColorMatrix N):=at_field z i
theorem one_curve (N a b:ℕ) (x:ℂ):
    atPoint ![1,x,1,1] (operator N a b)=N*x^a:=by
  let f:Ring N→+*ℂ:=(atPoint ![1,x,1,1]).toRingHom
  have c0:f.mapMatrix (Q N 0)=1:=by simpa [f] using col N ![1,x,1,1] 0
  have c1:f.mapMatrix (Q N 1)=x • 1:=by simpa [f] using col N ![1,x,1,1] 1
  have c2:f.mapMatrix (Q N 2)=1:=by simpa [f] using col N ![1,x,1,1] 2
  have c3:f.mapMatrix (Q N 3)=1:=by simpa [f] using col N ![1,x,1,1] 3
  change f (cap _ _)=_;rw [cap_map,c0]
  have H:f.mapMatrix (word (Q N) a b)=(x^a) • (1:ABJM.ColorMatrix N):=by
    simp only [word,map_mul,map_pow,c1,c2,c3,one_mul,one_pow,mul_one,smul_pow]
  rw [H];exact DibaryonDeterminantJet.scalar N _
theorem survives {N:ℕ} (hN:0<N) (a b:ℕ):operator N a b≠0:=by
  intro h;have E:=one_curve N a b 1;rw [h,map_zero,one_pow,mul_one] at E
  exact (Nat.cast_ne_zero.mpr hN.ne' : (N:ℂ)≠0) E.symm
def tower (N j:ℕ) (i:Fin (j+1)):Ring N:=operator N i (j-i)
theorem independent {N:ℕ} (hN:0<N) (j:ℕ):LinearIndependent ℂ (tower N j):=by
  classical
  apply Fintype.linearIndependent_iff.mpr;intro c hc k
  let p:ℂ[X]:=∑i:Fin (j+1),Polynomial.monomial (i:ℕ) (c i)
  have err (x:ℂ):p.eval x=0:=by
    have H:=congrArg (atPoint (N:=N) ![1,x,1,1]) hc
    simp only [map_sum,map_smul,map_zero,tower,one_curve,smul_eq_mul] at H
    have Z:(N:ℂ)*p.eval x=0:=by simpa only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Finset.mul_sum,mul_left_comm] using H
    exact (mul_eq_zero.mp Z).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
  have z:p=0:=Polynomial.funext (fun x=>by simp [err])
  have C:=congrArg (fun r:ℂ[X]=>r.coeff (k:ℕ)) z
  simpa [p,Polynomial.coeff_monomial,Finsupp.single_apply,Fin.val_inj] using C
end AdS4CFT3.DibaryonChiralRing
#print axioms AdS4CFT3.DibaryonChiralRing.commute
#print axioms AdS4CFT3.DibaryonChiralRing.independent
