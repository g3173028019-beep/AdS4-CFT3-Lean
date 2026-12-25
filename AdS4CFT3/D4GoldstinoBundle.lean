import AdS4CFT3.D4GoldstinoRestriction
import AdS4CFT3.DibaryonHyperplanes
import AdS4CFT3.DibaryonSections
import Mathlib.LinearAlgebra.Matrix.Adjugate
/-! Global geometry of the positive Goldstini over the actual *dual*
projective space of hyperplanes W=ker(f)⊂ℂ⁴. In the Fock representation
they are bivectors in W, with two external spin polarizations. Their
top exterior line is O(-4), not a trivial bundle of 64 vacua, nor O(+4)
(which would incorrectly identify a complex vector with a holomorphic
dual hyperplane parameter). -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoBundle
open Matrix MvPolynomial
open scoped LinearAlgebra.Projectivization
abbrev Four:=Fin 4→ℂ
abbrev M3:=Matrix (Fin 3) (Fin 3) ℂ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℂ
def lp (f x:Four):ℂ:=∑i,f i*x i
def dual (f:Four):DibaryonHyperplanes.Dual4 where
 toFun x:=lp f x.ofLp
 map_add' x y:=by simp [lp,mul_add,Finset.sum_add_distrib]
 map_smul' c x:=by simp [lp,smul_eq_mul,Finset.mul_sum,mul_left_comm]
theorem actual (f:Four) (h:dual f≠0) (x:ToricLift.E 3):
 x∈DibaryonHyperplanes.ker (Projectivization.mk ℂ (dual f) h) ↔ lp f x.ofLp=0:=Iff.rfl
def skip:Fin 4→Fin 3→Fin 4:=![![1,2,3],![0,2,3],![0,1,3],![0,1,2]]
theorem skips:(∀p j,skip p j≠p) ∧ (∀p,Function.Injective (skip p)) ∧
 (∀p i,p≠i→∃j,skip p j=i):=by decide
def frame (f:Four) (p:Fin 4) (b:Fin 3):Four:=fun i=>(if i=skip p b then 1 else 0)-(f (skip p b)/f p)*(if i=p then 1 else 0)
theorem ker_frame (f:Four) (p:Fin 4) (hp:f p≠0) (b:Fin 3):lp f (frame f p b)=0:=by
 simp [lp,frame,mul_sub,Finset.sum_sub_distrib,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,hp]
 field_simp [hp] <;> ring
theorem plane_coords (f:Four) (p:Fin 4) (a b:Fin 3):frame f p b (skip p a)=(if a=b then 1 else 0):=by
 simp [frame,skips.1, (skips.2.1 p).eq_iff]
/-- Columns of the next local frame in the current local frame. -/
def changeFrame (f:Four) (p q:Fin 4):M3:=fun a b=>frame f q b (skip p a)
def orient:Fin 4→ℂ:=![1,-1,1,-1]
theorem det_frame (f:Four) (p q:Fin 4) (hp:f p≠0) (hq:f q≠0):
 (changeFrame f p q).det=orient p*orient q*f p/f q:=by
 fin_cases p <;> fin_cases q <;> simp [Matrix.det_fin_three,changeFrame,frame,skip,orient] at hp hq ⊢
 all_goals field_simp [hp,hq] <;> ring
def wedge (u v:Four):M4:=fun i j=>u i*v j-u j*v i
def contraction (f:Four) (A:M4):Four:=fun j=>∑i,f i*A i j
theorem contract_wedge (f u v:Four):contraction f (wedge u v)=lp f u • v-lp f v • u:=by
 funext j;simp [contraction,wedge,lp,smul_eq_mul,Fin.sum_univ_four] <;> ring
theorem antisym (u v:Four):(wedge u v).transpose= -wedge u v:=by ext i j;simp [wedge] <;> ring
/-- Three bivector coefficients in the oriented (23,31,12) chart basis. -/
def bivChange (A:M3):M3:=A.adjugate.transpose
theorem biv_entry (A:M3) (i j:Fin 3):
 bivChange A i j=A (i+1) (j+1)*A (i+2) (j+2)-A (i+1) (j+2)*A (i+2) (j+1):=by
 fin_cases i <;> fin_cases j <;> simp [bivChange,Matrix.adjugate_fin_three] <;> ring
def doubleFrame (A:M3):Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ:=
 Matrix.fromBlocks (bivChange A) 0 0 (bivChange A)
theorem determinantF (A:M3):(doubleFrame A).det=A.det^4:=by
 simp only [doubleFrame,Matrix.det_fromBlocks_zero₂₁,bivChange,Matrix.det_transpose,
  Matrix.det_adjugate,Fintype.card_fin];norm_num;ring
theorem fock_top (f:Four) (p q:Fin 4) (hp:f p≠0) (hq:f q≠0):
 (doubleFrame (changeFrame f p q)).det=(f p/f q)^4:=by
 rw [determinantF,det_frame _ _ _ hp hq]
 have P:∀j:Fin 4,orient j^4=1:=by intro j;fin_cases j <;> norm_num [orient]
 simp only [div_pow,mul_pow,P,one_mul]
/-- Clutching scalar including the quantized Berry prequantum O(N);
the formula uses actual CP³=hyperplanes complex orientation. -/
theorem top_with_flux (f:Four) (p q:Fin 4) (hp:f p≠0) (hq:f q≠0) (N:ℕ):
 (f q/f p)^N*(doubleFrame (changeFrame f p q)).det=(f q/f p)^((N:ℤ)-4):=by
 rw [fock_top _ _ _ hp hq,zpow_sub₀ (div_ne_zero hq hp),zpow_natCast]
 simp [div_pow];field_simp [hp,hq]
end AdS4CFT3.D4GoldstinoBundle
#print axioms AdS4CFT3.D4GoldstinoBundle.fock_top
#print axioms AdS4CFT3.D4GoldstinoBundle.top_with_flux
