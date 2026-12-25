import AdS4CFT3.AdSSpinTransport

/-! The real four-component ambient AdS spinors carry an actual
nondegenerate alternating form. The ten independent Clifford bivectors
span its full symplectic Lie algebra and generate ambient rotations on
Clifford vectors. -/
noncomputable section
namespace AdS4CFT3.AdSSymplectic
open Geometry GravitinoClifford AdSSpinConnection

def omegaZ : ZMat := !![0,0,0,-1;0,0,1,0;0,-1,0,0;1,0,0,0]
def Ω : RMat := realMat omegaZ
def pairs : Fin 10 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def bivZ (p : Fin 10) : ZMat := G (pairs p).1*G (pairs p).2
def biv (p : Fin 10) : RMat := realMat (bivZ p)
def IsSymplecticLie (A : RMat) : Prop := A.transpose*Ω+Ω*A=0

theorem omega_skew : Ω.transpose = -Ω := by
  have h : omegaZ.transpose= -omegaZ := by decide
  ext i j;have hh:=congrFun (congrFun h i) j
  change omegaZ j i = -(omegaZ i j) at hh
  change (omegaZ j i:ℝ)= -(omegaZ i j:ℝ);rw [hh,Int.cast_neg]

theorem omega_square : Ω*Ω=-(1:RMat) := by
  have h : omegaZ*omegaZ=-(1:ZMat) := by decide
  rw [Ω,←matmap_mul,h];ext i j;by_cases hi:i=j <;> simp [real_entries,Matrix.one_apply,hi]

theorem omega_nondegenerate (v : Fiber→ℝ) (hv : Ω.mulVec v=0) : v=0 := by
  have h := congrArg Ω.mulVec hv
  rw [Matrix.mulVec_mulVec,omega_square,Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at h
  exact neg_eq_zero.mp h

private theorem biv_preserves_Z : ∀ p, (bivZ p).transpose*omegaZ+omegaZ*bivZ p=0 := by decide
theorem biv_preserves (p : Fin 10) : IsSymplecticLie (biv p) := by
  have h := congrArg realMat (biv_preserves_Z p)
  have add (A B : ZMat) : realMat (A+B)=realMat A+realMat B := by ext i j;simp [real_entries]
  rw [add,matmap_mul,matmap_mul] at h
  exact h.trans (by ext i j;rfl)

private theorem gram_Z : ∀ p q, (∑ i,∑ j, bivZ p i j*bivZ q i j)=(if p=q then (4:ℤ) else 0) := by decide

def coeff (A : RMat) (p : Fin 10) : ℝ := (∑ i,∑ j,biv p i j*A i j)/4

theorem coeff_basis (p q : Fin 10) : coeff (biv q) p=if p=q then 1 else 0 := by
  have h := congrArg (fun n : ℤ => (n:ℝ)) (gram_Z p q);push_cast at h
  unfold coeff
  change (∑ i,∑ j,(bivZ p i j:ℝ)*(bivZ q i j:ℝ))/4=_
  by_cases hh:p=q
  · rw [if_pos hh] at h ⊢;rw [h];norm_num
  · rw [if_neg hh] at h ⊢;rw [h];norm_num

/-- Integral kernel of the Frobenius projector onto the ten bivectors.
Checking integer matrix entries leaves the field-valued identity below
valid for *all* real endomorphisms. -/
private theorem kernel_Z : ∀ i j r s : Fiber,
    (∑ p, bivZ p i j * bivZ p r s) =
      2*((if i=r ∧ j=s then (1:ℤ) else 0)+omegaZ r j*omegaZ i s) := by decide

private theorem kernel_real (i j r s : Fiber) :
    (∑ p,biv p i j*biv p r s) =
      2*((if i=r ∧ j=s then (1:ℝ) else 0)+Ω r j*Ω i s) := by
  have h := congrArg (fun n : ℤ => (n:ℝ)) (kernel_Z i j r s)
  push_cast at h;by_cases hh:i=r ∧ j=s <;> simpa [biv,Ω,real_entries,hh] using h

theorem all_endomorphisms_projection (A : RMat) :
    (4:ℝ) • (∑ p, coeff A p • biv p) = 2 • (A+Ω*A.transpose*Ω) := by
  ext r s
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Matrix.add_apply]
  calc
    _ = ∑ p, ∑ i, ∑ j, (biv p i j*biv p r s)*A i j := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _
      unfold coeff;rw [show (4:ℝ)*(((∑ i,∑ j,biv p i j*A i j)/4)*biv p r s)=
        (∑ i,∑ j,biv p i j*A i j)*biv p r s by ring]
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
    _ = ∑ i,∑ j,(∑ p,biv p i j*biv p r s)*A i j := by
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp_rw [kernel_real]
      simp only [mul_add,add_mul,Finset.sum_add_distrib]
      simp [ite_and,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,
        Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum,mul_add]
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring

theorem symplectic_expansion (A : RMat) (h : IsSymplecticLie A) : ∑ p,coeff A p • biv p=A := by
  have hk : Ω*A.transpose*Ω=A := by
    have eqn : A.transpose*Ω=-(Ω*A) := eq_neg_of_add_eq_zero_left h
    rw [mul_assoc,eqn,mul_neg,←mul_assoc,omega_square,neg_mul,one_mul,neg_neg]
  have eqn:=all_endomorphisms_projection A;rw [hk] at eqn
  ext i j;have hh:= congrFun (congrFun eqn i) j
  change (4:ℝ)*((∑ p, coeff A p • biv p) i j)= (2:ℕ) • (A i j+A i j) at hh
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hh;linarith

/-- The bracket with the vector gamma is the signed ambient coordinate
rotation, including both timelike axes (basis uses twice the spin generator). -/
theorem bivector_vector : ∀ p a, (bivZ p*G a-G a*bivZ p) =
    ((if (pairs p).2=a then 2*sign5 a else 0):ℤ) • G (pairs p).1 -
    ((if (pairs p).1=a then 2*sign5 a else 0):ℤ) • G (pairs p).2 := by decide

end AdS4CFT3.AdSSymplectic
#print axioms AdS4CFT3.AdSSymplectic.symplectic_expansion
