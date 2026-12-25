import AdS4CFT3.D4GoldstinoLevels
import AdS4CFT3.D4BosonicCharacter
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
/-! The first Goldstino level as the actual global holomorphic bivector
syzygy. Exactness is proved by the polynomial Euler contraction homotopy;
no Borel–Weil formula, normal-ordering guess or assumed SU₄ multiplicity. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoKoszul
open MvPolynomial
abbrev P:=MvPolynomial (Fin 4) ℂ
abbrev H (n:ℕ):=homogeneousSubmodule (Fin 4) ℂ n
local instance hfinite (n:ℕ):Module.Finite ℂ (H n):=
 Module.finite_of_finrank_pos (by rw [ABJM.four_variable_homogeneous_rank];exact Nat.choose_pos (by omega))
def skew {T:Type*} [AddCommGroup T] (a:Fin 6→T) : Fin 4→Fin 4→T:=
 ![![0,a 0,a 1,a 2],![-a 0,0,a 3,a 4],![-a 1,-a 3,0,a 5],![-a 2,-a 4,-a 5,0]]
def pull {T:Type*} (u:Fin 4→Fin 4→T):Fin 6→T:=![u 0 1,u 0 2,u 0 3,u 1 2,u 1 3,u 2 3]
theorem skew_alt {T:Type*} [AddCommGroup T] (a:Fin 6→T) (i j:Fin 4):skew a i j= -skew a j i:=by
 fin_cases i <;> fin_cases j <;> simp [skew]
theorem pull_skew {T:Type*} [AddCommGroup T] (a:Fin 6→T):pull (skew a)=a:=by funext j;fin_cases j <;> rfl
theorem skew_diff {T:Type*} [AddCommGroup T] (u:Fin 4→Fin 4→T) (i j:Fin 4):
 skew (pull (fun k l=>u k l-u l k)) i j=u i j-u j i:=by
 fin_cases i <;> fin_cases j <;> simp [skew,pull]
theorem skew_add {T:Type*} [AddCommGroup T] (a b:Fin 6→T) (i j:Fin 4):
 skew (a+b) i j=skew a i j+skew b i j:=by fin_cases i <;> fin_cases j <;> simp [skew,add_comm]
theorem skew_smul {T:Type*} [AddCommGroup T] [Module ℂ T] (c:ℂ) (a:Fin 6→T) (i j:Fin 4):
 skew (c • a) i j=c • skew a i j:=by fin_cases i <;> fin_cases j <;> simp [skew]
def one (n:ℕ):(Fin 4→H n)→ₗ[ℂ] H (n+1) where
 toFun v:=⟨∑i,X i*(v i).val,(H (n+1)).sum_mem fun i _=>by
  rw [mul_comm];exact (v i).property.mul (isHomogeneous_X ℂ i)⟩
 map_add' x y:=by apply Subtype.ext;simp [mul_add,Finset.sum_add_distrib]
 map_smul' c x:=by apply Subtype.ext;simp [mul_smul_comm,Finset.smul_sum]
def two (n:ℕ):(Fin 6→H n)→ₗ[ℂ] (Fin 4→H (n+1)) where
 toFun a:=fun j=>one n (fun i=>skew a i j)
 map_add' a b:=by
  funext j;change one n (fun i=>skew (a+b) i j)=_
  simp only [skew_add];exact (one n).map_add _ _
 map_smul' c a:=by
  funext j;change one n (fun i=>skew (c • a) i j)=_
  simp only [skew_smul];exact (one n).map_smul c _
def pd (n:ℕ) (i:Fin 4) (p:H (n+1)):H n:=⟨pderiv i p.val,by simpa using p.property.pderiv (i:=i)⟩
theorem scalar (n:ℕ) (p:H (n+1)):one n (fun i=>pd n i p)=((n:ℂ)+1) • p:=by
 apply Subtype.ext;change (∑i,X i*pderiv i p.val)=((n:ℂ)+1) • p.val
 rw [p.property.sum_X_mul_pderiv,←Nat.cast_smul_eq_nsmul ℂ];norm_num
theorem one_onto (n:ℕ):Function.Surjective (one n):=by
 intro p;refine ⟨((n:ℂ)+1)⁻¹ • (fun i=>pd n i p),?_⟩
 rw [map_smul,scalar,inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero n)]
theorem square_zero (n:ℕ) (a:Fin 6→H n):one (n+1) (two n a)=0:=by
 apply Subtype.ext;change (∑j,X j*∑i,X i*(skew a i j).val)=0
 simp [Fin.sum_univ_four,skew];ring
theorem product_rule (v:Fin 4→P) (j:Fin 4):pderiv j (∑i,X i*v i)=v j+∑i,X i*pderiv j (v i):=by
 classical
 simp [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,ite_mul,Finset.sum_add_distrib,add_comm]
def up (n:ℕ) (v:Fin 4→H (n+1)):Fin 6→H n:=pull (fun i j=>pd n i (v j)-pd n j (v i))
theorem homotopy (n:ℕ) (v:Fin 4→H (n+1)) (hv:one (n+1) v=0):two n (up n v)=((n:ℂ)+2) • v:=by
 funext j;apply Subtype.ext
 change (∑i,X i*(skew (up n v) i j).val)=((n:ℂ)+2) • (v j).val
 simp only [up,skew_diff,Submodule.coe_sub,pd,mul_sub,Finset.sum_sub_distrib,(v j).property.sum_X_mul_pderiv]
 have e:(∑i,X i*(v i).val)=0:=congrArg Subtype.val hv
 have g:=product_rule (fun i=>(v i).val) j;rw [e,map_zero] at g
 rw [←Nat.cast_smul_eq_nsmul ℂ]
 push_cast
 linear_combination (norm:=module) g
theorem exactness (n:ℕ):LinearMap.range (two n)=LinearMap.ker (one (n+1)):=by
 apply le_antisymm
 · rintro v ⟨a,rfl⟩;exact square_zero n a
 · intro v hv
   refine ⟨((n:ℂ)+2)⁻¹ • up n v,?_⟩
   rw [map_smul,homotopy n v hv,inv_smul_smul₀ (by exact_mod_cast (by omega : n+2≠0))]
theorem rank (n:ℕ):2*Module.finrank ℂ (LinearMap.ker (two n))=n*(n+1)*(n+3):=by
 have R:=(two n).finrank_range_add_finrank_ker
 have S:=(one (n+1)).finrank_range_add_finrank_ker
 rw [exactness] at R
 rw [LinearMap.range_eq_top.mpr (one_onto _),finrank_top] at S
 simp only [Module.finrank_pi_fintype,ABJM.four_variable_homogeneous_rank,Finset.sum_const,
  Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at R S
 have a:=D4BosonicCharacter.choose3 n
 have b:=D4BosonicCharacter.choose3 (n+1)
 have c:=D4BosonicCharacter.choose3 (n+1+1)
 ring_nf at a b c R S ⊢
 omega
end AdS4CFT3.D4GoldstinoKoszul
#print axioms AdS4CFT3.D4GoldstinoKoszul.exactness
#print axioms AdS4CFT3.D4GoldstinoKoszul.rank
