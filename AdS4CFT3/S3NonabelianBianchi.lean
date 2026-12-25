import AdS4CFT3.S3SmoothFrame
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Nonabelian Bianchi identity in the actual round three-sphere frame
All entries are smooth functions on the ambient quaternion space; the ambient
calculus is restricted to the unit sphere for physical statements. No Bianchi
or integration-by-parts identity is imposed as an input. -/
noncomputable section
namespace AdS4CFT3.OneLoop.BPS
open Frame Matrix MatrixModes MeasureTheory
open scoped Matrix
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
abbrev M (N:ℕ):=Matrix (Fin N) (Fin N) Sm
abbrev Connection (N:ℕ):=Fin 3→M N
def ev (q:H):Sm→+*ℂ:=(Pi.evalRingHom _ q).comp alg.toSubalgebra.val.toRingHom
def evalM {N:ℕ} (q:H):M N→+*Matrix (Fin N) (Fin N) ℂ:=(ev q).mapMatrix
theorem evalM_dagger {N:ℕ} (q:H) (X:M N):evalM q Xᴴ=(evalM q X)ᴴ:=rfl
def md {N:ℕ} (i:Fin 3):M N→+M N:=(dv i).mapMatrix
theorem md_mul {N:ℕ} (i:Fin 3) (X Y:M N) : md i (X*Y)=md i X*Y+X*md i Y := by
  apply Matrix.ext;intro j k
  change dv i (∑a,X j a*Y a k)=(∑a,dv i (X j a)*Y a k)+(∑a,X j a*dv i (Y a k))
  simp only [map_sum,dv_mul,Finset.sum_add_distrib]
private theorem dv_dagger (i:Fin 3) (f:Sm) : dv i (star f)=star (dv i f) := by
  ext q
  have h:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp q ((sc f).differentiable (by simp) q).hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f.val) q (frame i q)=Complex.conjCLE (E i f.val q)
  rw [h.fderiv];rfl
theorem md_dagger {N:ℕ} (i:Fin 3) (X:M N):md i Xᴴ=(md i X)ᴴ:=by
  apply Matrix.ext;intro j k;exact dv_dagger i (X k j)
theorem md_cyclic {N:ℕ} (X:M N):md 0 (md 1 X)=md 1 (md 0 X)+(md 2 X+md 2 X) ∧
    md 1 (md 2 X)=md 2 (md 1 X)+(md 0 X+md 0 X) ∧
    md 2 (md 0 X)=md 0 (md 2 X)+(md 1 X+md 1 X) := by
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;> intro j k
  · exact (sub_eq_iff_eq_add.mp (cyclic_dv (X j k)).1).trans (add_comm _ _)
  · exact (sub_eq_iff_eq_add.mp (cyclic_dv (X j k)).2.1).trans (add_comm _ _)
  · exact (sub_eq_iff_eq_add.mp (cyclic_dv (X j k)).2.2).trans (add_comm _ _)
def bracket {N:ℕ} (X Y:M N):M N:=X*Y-Y*X
def cov {N:ℕ} (A:Connection N) (i:Fin 3) (X:M N):M N:=md i X+bracket (A i) X
def F {N:ℕ} (A:Connection N) (i j k:Fin 3):M N:=md j (A k)-md k (A j)-(A i+A i)+bracket (A j) (A k)
/-- The components of ⋆F, with the same positively oriented SU(2) frame as
the bracket [E_i,E_j]=2 ε_ijk E_k. -/
def magnetic {N:ℕ} (A:Connection N):Fin 3→M N:=![F A 0 1 2,F A 1 2 0,F A 2 0 1]
theorem bianchi {N:ℕ} (A:Connection N) : ∑i:Fin 3,cov A i (magnetic A i)=0 := by
  simp only [Fin.sum_univ_three,show magnetic A 0=F A 0 1 2 by rfl,show magnetic A 1=F A 1 2 0 by rfl,
    show magnetic A 2=F A 2 0 1 by rfl,cov,F,bracket,map_add,map_sub,md_mul]
  rw [(md_cyclic (A 2)).1,(md_cyclic (A 0)).2.1,(md_cyclic (A 1)).2.2]
  simp only [add_mul,mul_add,sub_mul,mul_sub,mul_assoc];abel
def compactReal {N:ℕ} (A:Connection N):Prop:=∀i,(A i)ᴴ= - A i
theorem cov_dagger {N:ℕ} (A:Connection N)(ha:compactReal A)(i:Fin 3)(X:M N):
    (cov A i X)ᴴ=cov A i Xᴴ := by
  simp only [cov,bracket,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,ha i,md_dagger,Matrix.mul_neg,Matrix.neg_mul];abel
private theorem trace_comm {N:ℕ} (A X Y:M N) :
    ((A*X-X*A)*Y).trace+(X*(A*Y-Y*A)).trace=0 := by
  rw [←Matrix.trace_add,show (A*X-X*A)*Y+X*(A*Y-Y*A)=A*(X*Y)-(X*Y)*A by simp only [sub_mul,mul_sub,mul_assoc];abel,
    Matrix.trace_sub,Matrix.trace_mul_comm A,sub_self]
theorem divergence_product {N:ℕ}(A:Connection N)(ha:compactReal A)(i:Fin 3)(X Y:M N) :
    dv i (Xᴴ*Y).trace=((cov A i X)ᴴ*Y).trace+(Xᴴ*cov A i Y).trace := by
  rw [show dv i (Xᴴ*Y).trace=(md i (Xᴴ*Y)).trace from AddMonoidHom.map_trace (dv i) _,
    md_mul,Matrix.trace_add,cov_dagger _ ha]
  simp only [cov,bracket,add_mul,mul_add,Matrix.trace_add]
  linear_combination -(trace_comm (A i) Xᴴ Y)
theorem bogomolny_density_div {N:ℕ}(A:Connection N)(ha:compactReal A)(s:M N):
    (∑i:Fin 3,dv i (sᴴ*magnetic A i).trace)=∑i:Fin 3,((cov A i s)ᴴ*magnetic A i).trace := by
  simp_rw [divergence_product A ha]
  rw [Finset.sum_add_distrib]
  suffices HH:(∑i:Fin 3,(sᴴ*cov A i (magnetic A i)).trace)=0 by rw [HH,add_zero]
  rw [←Matrix.trace_sum,←Finset.mul_sum,bianchi,mul_zero,Matrix.trace_zero]
#print axioms bianchi
#print axioms bogomolny_density_div
end AdS4CFT3.OneLoop.BPS
