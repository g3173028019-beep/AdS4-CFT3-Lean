import AdS4CFT3.D4FluxExtremalKKDoublet

/-! # Linear independence of physical multi-particle KK product waves

Holding all but one lens point fixed separates tensor coefficients.
This proves independence in the space of genuine functions on the
finite product of geometric lens quotients; an abstract tensor
product or a degeneracy count would not suffice. The all-zero
particle limit is the constant vacuum function. -/
noncomputable section
namespace AdS4CFT3.D4FluxKKProductWaves
open D4FluxExtremalKKDoublet (wave Mode lens_independent)
def pair {ι κ X Y:Type*} (a:ι→X→ℂ) (b:κ→Y→ℂ) (z:ι×κ) (x:X×Y):ℂ:=a z.1 x.1*b z.2 x.2
theorem pair_free {ι κ X Y:Type*} [Fintype ι] [Fintype κ] {a:ι→X→ℂ} {b:κ→Y→ℂ}
    (A:LinearIndependent ℂ a) (B:LinearIndependent ℂ b):LinearIndependent ℂ (pair a b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr;intro g H z
  have left (y:Y):∀i,(∑j,g (i,j)*b j y)=0:=by
    apply Fintype.linearIndependent_iff.mp A
    funext x;have K:=congrFun H (x,y)
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,pair] at K
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    calc
      _=∑i,∑j,g (i,j)*(a i x*b j y):=by
         apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_mul]
         apply Finset.sum_congr rfl;intro j _;ring
      _=0:=K
  apply Fintype.linearIndependent_iff.mp B (fun j=>g (z.1,j)) _ z.2
  funext y;simpa [Finset.sum_apply] using left y z.1
def prepend (X:Type*) (n:ℕ):X×(Fin n→X)≃(Fin (n+1)→X) where
  toFun z:=Fin.cons z.1 z.2
  invFun f:=(f 0,Fin.tail f)
  left_inv z:=by simp
  right_inv f:=by simp
def ordered {ι X:Type*} (a:ι→X→ℂ) (n:ℕ) (u:Fin n→ι) (x:Fin n→X):ℂ:=∏i,a (u i) (x i)
theorem one_more {ι X:Type*} (a:ι→X→ℂ) (n:ℕ) (z:ι×(Fin n→ι)) (y:X×(Fin n→X)):
    ordered a (n+1) (prepend _ n z) (prepend _ n y)=pair a (ordered a n) z y := by
  simp [ordered,pair,prepend,Fin.prod_univ_succ]
theorem all_free {ι X:Type*} [Fintype ι] {a:ι→X→ℂ} (A:LinearIndependent ℂ a):
    (n:ℕ)→LinearIndependent ℂ (ordered a n)
  | 0=>by
    apply Fintype.linearIndependent_iff.mpr;intro g H i
    have E:=congrFun H (Fin.elim0:Fin 0→X)
    simpa [ordered,Finset.sum_apply,Fintype.sum_unique,show i=default from Subsingleton.elim _ _] using E
  | n+1=>by
    apply Fintype.linearIndependent_iff.mpr;intro g H i
    have I:=pair_free A (all_free A n)
    have e:∑z:ι×(Fin n→ι),g (prepend ι n z) • pair a (ordered a n) z=0:=by
      funext y;have K:=congrFun H (prepend X n y)
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at K ⊢
      rw [←Equiv.sum_comp (prepend ι n) (fun u=>g u*ordered a (n+1) u (prepend X n y))] at K
      simpa only [one_more] using K
    simpa using Fintype.linearIndependent_iff.mp I _ e ((prepend ι n).symm i)
theorem scalar_particles (k:ℕ) [NeZero k] (m:ℤ) (n:ℕ):
    LinearIndependent ℂ (ordered (wave k m) n):=all_free (lens_independent k m) n
end AdS4CFT3.D4FluxKKProductWaves
#print axioms AdS4CFT3.D4FluxKKProductWaves.scalar_particles
