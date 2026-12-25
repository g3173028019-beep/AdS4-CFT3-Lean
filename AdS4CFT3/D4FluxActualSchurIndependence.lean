import AdS4CFT3.D4FluxActualSchurQuotient
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.WellFounded

/-! # Independence of the finite-N holomorphic dressed Schur states

The increasing power profile has a unique determinant monomial in its
own increasing order. Distinct increasing profiles have disjoint
permutation-orbit supports, even after level-k dressing, as long as
k>0. Taking coefficients of the actual dressed polynomial and then
cancelling the sea proves independence of the true Cartan states. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurIndependence
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Profile Polys w alt)
open D4FluxActualSchurQuotient
abbrev Occupation (N:ℕ):={u:Profile N // StrictMono u}
def exponents {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):(Fin N × Fin 4)→₀ℕ:=
  ∑i:Fin N,Finsupp.single (i,a) (k*u i)
theorem entry {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N) (i:Fin N) (b:Fin 4):
    exponents k a u (i,b)=if a=b then k*u i else 0:=by
  classical
  simp only [exponents,Finset.sum_apply',Finsupp.single_apply,Prod.mk.injEq]
  by_cases h:a=b
  · simp [h]
  · simp [h,Ne.symm h]
theorem exponent_injective {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    Function.Injective (exponents (N:=N) k a):=by
  intro u v h;funext i
  have E:=congrArg (fun x:(Fin N × Fin 4)→₀ℕ=>x (i,a)) h
  simp only [entry,ite_true] at E
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) E
theorem dressed_product {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):
    (∏i:Fin N,w k a i^u i)=monomial (exponents k a u) (1:ℂ):=by
  classical
  simp only [w,←pow_mul]
  simp only [X_pow_eq_monomial]
  unfold exponents
  rw [monomial_sum_index, C_1,one_mul]
theorem dressed_alt_expansion {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):
    alt k a u=∑p:Equiv.Perm (Fin N),
      monomial (exponents k a (u∘p)) (↑↑(Equiv.Perm.sign p):ℂ):=by
  classical
  rw [alt,Matrix.det_apply']
  apply Finset.sum_congr rfl;intro p _
  change (↑↑(Equiv.Perm.sign p):Polys N)*(∏i:Fin N,w k a i^(u∘p) i)=_
  rw [dressed_product k a (u∘p)]
  rw [show ((Equiv.Perm.sign p : ℤ):Polys N)=C ((Equiv.Perm.sign p : ℤ):ℂ) by simp,C_mul_monomial,mul_one]
theorem increasing_unique {N:ℕ} (u v:Occupation N) (p:Equiv.Perm (Fin N))
    (e:v.val∘p=u.val):v=u ∧ p=1:=by
  have E:Set.range v.val=Set.range u.val:=by
    rw [←e,Set.range_comp,p.surjective.range_eq,Set.image_univ]
  have H:v.val=u.val:=(v.property.range_inj_of_wellFoundedLT u.property).mp E
  refine ⟨Subtype.ext H,?_⟩
  rw [H] at e
  apply Equiv.ext;intro i
  exact u.property.injective (congrFun e i)
theorem actual_coefficient {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4)
    (u v:Occupation N):
    (alt k a v.val).coeff (exponents k a u.val)=if u=v then 1 else 0:=by
  classical
  rw [dressed_alt_expansion,coeff_sum]
  by_cases h:u=v
  · subst v
    rw [if_pos rfl,Finset.sum_eq_single (1:Equiv.Perm (Fin N))]
    · simp [coeff_monomial]
    · intro p _ ne
      rw [coeff_monomial,if_neg]
      intro E
      have H:=exponent_injective k a E
      exact ne (increasing_unique u u p H.symm).2
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero;intro p _
    rw [coeff_monomial,if_neg]
    intro E
    have H:=exponent_injective k a E
    exact h (increasing_unique u v p H.symm).1.symm
theorem actual_alternants_independent {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    LinearIndependent ℂ (fun u:Occupation N=>alt k a u.val):=by
  classical
  rw [linearIndependent_iff'];intro s g h u hu
  have E:=congrArg (fun p:Polys N=>p.coeff (exponents k a u.val)) h
  simp only [coeff_sum,smul_eq_C_mul,coeff_C_mul,actual_coefficient,map_zero] at E
  rw [Finset.sum_eq_single_of_mem u hu] at E
  · simpa using E
  · intro v _ ne;simp [Ne.symm ne]
theorem actual_schur_independent {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    LinearIndependent ℂ (fun u:Occupation N=>dressedSchur k a u.val):=by
  rw [linearIndependent_iff'];intro s g h u hu
  apply (linearIndependent_iff'.mp (actual_alternants_independent k a)) s g _ u hu
  have H:=congrArg (fun p:Polys N=>alt k a (fun i:Fin N=>i.val)*p) h
  rw [Finset.mul_sum,mul_zero] at H
  simpa only [mul_smul_comm,actual_bialternant] using H
theorem each_state_nonzero {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4) (u:Occupation N):
    dressedSchur k a u.val≠0:=(actual_schur_independent k a).ne_zero u
end AdS4CFT3.D4FluxActualSchurIndependence
#print axioms AdS4CFT3.D4FluxActualSchurIndependence.actual_coefficient
#print axioms AdS4CFT3.D4FluxActualSchurIndependence.actual_schur_independent
