import AdS4CFT3.MellinEvenKKElastic
import AdS4CFT3.MellinEvenKKR4OPE
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Every even KK intermediate channel in the one-loop highest logarithm

The assumed complete mean-field two-particle frame at τ=2m+2 has one
vector for each p=2,4,…,τ. Its length is the physical generalized-free
weight, not one. Parseval gives a *sum of matrix elements*, not a product
of averaged eigenvalues. The actual second Fréchet-ray derivative is
polarized before projecting, so A and H never need to commute. -/
namespace AdS4CFT3.MellinEvenKKCutFrame
open Finset Real
open scoped InnerProductSpace
noncomputable section
abbrev Space (m:ℕ):=EuclideanSpace ℝ (Fin (m+1))
abbrev Op (m:ℕ):=Space m→L[ℝ]Space m
structure Frame (m:ℕ) where
  e:OrthonormalBasis (Fin (m+1)) ℝ (Space m)
  free:Fin (m+1)→ℝ
  positive:∀a,0<free a
def phys {m:ℕ}(F:Frame m)(a:Fin (m+1)):Space m:=sqrt (F.free a) • F.e a
def entry {m:ℕ}(F:Frame m)(z:Space m)(a:Fin (m+1)):ℝ:=⟪phys F a,z⟫_ℝ
theorem parseval {m:ℕ}(F:Frame m)(z u:Space m):
    ⟪z,u⟫_ℝ=∑a,entry F z a*entry F u a/F.free a:=by
  rw [←F.e.sum_inner_mul_inner z u]
  apply sum_congr rfl;intro a _
  simp only [entry,phys,real_inner_smul_left]
  rw [real_inner_comm (F.e a) z]
  have h:=sq_sqrt (F.positive a).le
  apply (eq_div_iff (F.positive a).ne').2
  linear_combination -⟪F.e a,z⟫_ℝ*⟪F.e a,u⟫_ℝ*h
theorem complete {m:ℕ}(F:Frame m)(z:Space m)(e:∀a,entry F z a=0):z=0:=by
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [parseval F z z];simp [e]
def ray {m:ℕ}(A:Op m)(r:ℝ):Op m:=NormedSpace.exp (r • A)
theorem second {m:ℕ}(A:Op m):iteratedDeriv 2 (ray A) 0=A*A:=by
  have e:deriv (ray A)=fun r=>ray A r*A:=funext (fun r=>(hasDerivAt_exp_smul_const A r).deriv)
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  have d:HasDerivAt (fun r=>ray A r*A) ((ray A 0*A)*A) (0:ℝ):=(hasDerivAt_exp_smul_const A 0).mul_const A
  calc
    _=deriv (fun r=>ray A r*A) 0:=congrArg (fun f:ℝ→Op m=>deriv f 0) e
    _=(ray A 0*A)*A:=d.deriv
    _=A*A:=by
      have f:(0:ℝ) • A=(0:Op m):=by ext x : 1;change (0:ℝ) • A x=0;rw [zero_smul]
      rw [ray,f,NormedSpace.exp_zero,one_mul]
def jet {m:ℕ}(A:Op m)(L:ℝ):Op m:=(1/2:ℝ) • iteratedDeriv 2 (ray ((L/2) • A)) 0
theorem expansion {m:ℕ}(A:Op m)(L:ℝ):jet A L=(L^2/8) • (A*A):=by
  have f (r:ℝ):(r • A)*(r • A)=(r*r) • (A*A):=by
    ext x : 1;change r • A (r • A x)=(r*r) • A (A x)
    rw [map_smul,smul_smul]
  rw [jet,second,f,smul_smul,show (1/2:ℝ)*(L/2*(L/2))=L^2/8 by ring]
theorem polarized {m:ℕ}(A H:Op m)(L:ℝ):jet (A+H) L-jet A L-jet H L=(L^2/8) • (A*H+H*A):=by
  simp only [expansion,add_mul,mul_add,smul_add];abel
def isSym {m:ℕ}(A:Op m):Prop:=∀x y,⟪x,A y⟫_ℝ=⟪A x,y⟫_ℝ
/-- The combined R|D⁶R⁴ and R⁴|R⁴ coefficient at c_T^(-10/3). -/
def full {m:ℕ}(A H V:Op m)(x:Space m)(L:ℝ):ℝ:=
  ⟪x,((jet (A+H) L-jet A L-jet H L)+jet V L) x⟫_ℝ
theorem coefficient {m:ℕ}(A H V:Op m)(sa:isSym A)(sh:isSym H)(sv:isSym V)(x:Space m)(L:ℝ):
    full A H V x L=L^2/4*⟪A x,H x⟫_ℝ+L^2/8*⟪V x,V x⟫_ℝ:=by
  rw [full,polarized,expansion]
  change ⟪x,(L^2/8) • (A (H x)+H (A x))+(L^2/8) • V (V x)⟫_ℝ=_
  simp only [inner_add_right,real_inner_smul_right,sa x (H x),sh x (A x),sv x (V x)]
  rw [real_inner_comm (A x) (H x)];ring
theorem kk_sum {m:ℕ}(F:Frame m)(A H V:Op m)(sa:isSym A)(sh:isSym H)(sv:isSym V)(x:Space m)(L:ℝ):
    full A H V x L=L^2/4*(∑a,entry F (A x) a*entry F (H x) a/F.free a)+
      L^2/8*(∑a,entry F (V x) a*entry F (V x) a/F.free a):=by
  rw [coefficient A H V sa sh sv,parseval F (A x) (H x),parseval F (V x) (V x)]
#print axioms kk_sum
end
end AdS4CFT3.MellinEvenKKCutFrame
