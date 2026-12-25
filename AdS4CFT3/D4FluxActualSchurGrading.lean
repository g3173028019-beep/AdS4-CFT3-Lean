import AdS4CFT3.D4FluxActualSchurQuotient
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Charge and permutation invariance of the actual bialternant quotient

A quotient of homogeneous polynomials is homogeneous whenever the
divisor is nonzero. We prove the statement using the full finite
homogeneous decomposition, so the degree is a polynomial fact, not
just a charge assigned to the occupation label. Determinants transform
with the same permutation sign in numerator and filled sea; cancelling
it proves Weyl invariance of the global quotient. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurGrading
open Matrix MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Profile Polys w)
open D4FluxActualSchurQuotient
theorem component_mul_shift {σ:Type*} {p q:MvPolynomial σ ℂ}
    (m n:ℕ) (hp:p.IsHomogeneous m):
    homogeneousComponent (m+n) (p*q)=p*homogeneousComponent n q:=by
  classical
  let s:=Finset.range (q.totalDegree+1)
  nth_rewrite 1 [←sum_homogeneousComponent q]
  change homogeneousComponent (m+n) (p*∑ i∈s,homogeneousComponent i q)=_
  rw [Finset.mul_sum,map_sum]
  simp_rw [homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous _ _)),Nat.add_right_inj]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by
      have :¬n<q.totalDegree+1:=by simpa [s] using hn
      omega),mul_zero]
theorem homogeneous_quotient {σ:Type*} {p q:MvPolynomial σ ℂ} {m l:ℕ}
    (hp:p.IsHomogeneous m) (hn:p≠0) (hm:m≤l) (hr:(p*q).IsHomogeneous l):
    q.IsHomogeneous (l-m):=by
  have H:=component_mul_shift (q:=q) m (l-m) hp
  rw [Nat.add_sub_of_le hm,homogeneousComponent_eq_self hr] at H
  have E:=mul_left_cancel₀ hn H
  rw [E]
  exact homogeneousComponent_isHomogeneous _ _
theorem numerator_degree {N:ℕ} (u:Profile N): (numerator u).IsHomogeneous (∑i,u i):=by
  classical
  simp only [numerator,Matrix.det_apply',Matrix.of_apply]
  apply IsHomogeneous.sum;intro p _
  have H:(∏i:Fin N,(X i:P N)^u (p i)).IsHomogeneous (∑i,u (p i)):=by
    exact IsHomogeneous.prod _ _ _ (fun i _=>isHomogeneous_X_pow _ _)
  rw [Equiv.sum_comp p u] at H
  have T : ((Equiv.Perm.sign p : ℤ):P N)=C ((Equiv.Perm.sign p : ℤ):ℂ) := by simp
  rw [T]
  exact H.C_mul ((Equiv.Perm.sign p : ℤ):ℂ)
theorem schur_degree {N:ℕ} (u:Profile N) (h:(∑i:Fin N,i.val)≤∑i,u i):
    (schur u).IsHomogeneous ((∑i,u i)-∑i:Fin N,i.val):=by
  exact homogeneous_quotient (numerator_degree (fun i:Fin N=>i.val))
    (sea_ne N) h (bialternant u ▸ numerator_degree u)
theorem actual_degree {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N)
    (h:(∑i:Fin N,i.val)≤∑i,u i):
    (dressedSchur k a u).IsHomogeneous (k*((∑i,u i)-∑i:Fin N,i.val)) :=
  (schur_degree u h).aeval _ (fun i=>isHomogeneous_X_pow (i,a) k)
theorem numerator_permutation {N:ℕ} (p:Equiv.Perm (Fin N)) (u:Profile N):
    rename (R:=ℂ) p (numerator u)=
      (↑↑(Equiv.Perm.sign p):P N)*numerator u:=by
  simp only [numerator,AlgHom.map_det]
  have E:(rename (R:=ℂ) p).mapMatrix (Matrix.of fun i j=>(X j:P N)^u i)=
      (Matrix.of fun i j=>(X j:P N)^u i).submatrix id p:=by
    apply Matrix.ext;intro i j
    change rename (R:=ℂ) p (X j^u i)=X (p j)^u i
    simp
  rw [E,det_permute']
theorem schur_permutation {N:ℕ} (p:Equiv.Perm (Fin N)) (u:Profile N):
    rename (R:=ℂ) p (schur u)=schur u:=by
  have H:=congrArg (rename (R:=ℂ) p) (bialternant u)
  change rename p (numerator (fun i:Fin N=>i.val)*schur u)=_ at H
  rw [map_mul,numerator_permutation,numerator_permutation] at H
  have S:(↑↑(Equiv.Perm.sign p):P N)≠0:=by
    exact IsUnit.ne_zero (IsUnit.map (Int.castRingHom (P N)) (Equiv.Perm.sign p).isUnit)
  rw [mul_assoc] at H
  apply mul_left_cancel₀ (sea_ne N)
  apply mul_left_cancel₀ S
  change _= (↑↑(Equiv.Perm.sign p):P N)*(sea N*schur u)
  rw [bialternant];exact H
/-- On any actual Cartan tuple and any permutation the dressed polynomial
    has exactly equal value, including coincidence configurations. -/
theorem actual_weyl {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N)
    (p:Equiv.Perm (Fin N)) (v:Fin N × Fin 4→ℂ):
    eval (fun ia=>v (p ia.1,ia.2)) (dressedSchur k a u)=
      eval v (dressedSchur k a u):=by
  unfold dressedSchur dress
  have E (x:Fin N × Fin 4→ℂ):
      (eval x).comp (MvPolynomial.aeval (w k a)).toRingHom=
       eval (fun i=>x (i,a)^k):=by
    apply MvPolynomial.ringHom_ext
    · intro c;simp
    · intro i;simp [w]
  change (eval (fun ia=>v (p ia.1,ia.2))).comp
    (MvPolynomial.aeval (w k a)).toRingHom (schur u)=
      (eval v).comp (MvPolynomial.aeval (w k a)).toRingHom (schur u)
  rw [E,E]
  change eval ((fun i=>v (i,a)^k)∘p) (schur u)=eval (fun i=>v (i,a)^k) (schur u)
  rw [←MvPolynomial.eval_rename,schur_permutation]
/-- Independent residual phases are cancelled by the actual determinant
    dressing power. No square root of a coordinate is used. -/
theorem actual_residual {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N)
    (g:Fin N→ℂ) (hg:∀i,g i^k=1) (v:Fin N × Fin 4→ℂ):
    eval (fun ia=>g ia.1*v ia) (dressedSchur k a u)=eval v (dressedSchur k a u):=by
  unfold dressedSchur dress
  have E (x:Fin N × Fin 4→ℂ):
      (eval x).comp (MvPolynomial.aeval (w k a)).toRingHom=
       eval (fun i=>x (i,a)^k):=by
    apply MvPolynomial.ringHom_ext
    · intro c;simp
    · intro i;simp [w]
  change (eval (fun ia=>g ia.1*v ia)).comp
    (MvPolynomial.aeval (w k a)).toRingHom (schur u)=
    (eval v).comp (MvPolynomial.aeval (w k a)).toRingHom (schur u)
  rw [E,E]
  simp [mul_pow,hg]
end AdS4CFT3.D4FluxActualSchurGrading
#print axioms AdS4CFT3.D4FluxActualSchurGrading.actual_degree
#print axioms AdS4CFT3.D4FluxActualSchurGrading.actual_weyl
#print axioms AdS4CFT3.D4FluxActualSchurGrading.actual_residual
