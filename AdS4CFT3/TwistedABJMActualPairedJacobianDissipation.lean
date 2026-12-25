import AdS4CFT3.TwistedABJMActualPairedJacobianBlocks
import Mathlib.LinearAlgebra.Matrix.PosDef
/-!
# Signless and ordinary actual paired dissipation blocks

The exact physical quadratic forms are one half of the double
sums D_ij(v_i±v_j)^2. In particular H is positive definite
because all true self edges dissipate, whereas L is semidefinite.
The singular large near-wall self edge enters H, not L. These
statements do not assume a radial spacing or a uniform angular gap.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset
variable {N:ℕ}

lemma paired_D_symmetric(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))(i j:Fin N):
    pairedEdgeD g j i=pairedEdgeD g i j:=by
  simp [pairedEdgeD,paired_imag_symm g P i j]

lemma paired_H_action(g:Fin N→Fin N→ℂ)(v:Fin N→ℝ)(i:Fin N):
    (pairedCSH g *ᵥ v) i=∑j:Fin N,pairedEdgeD g i j*(v i+v j):=by
  rw [pairedCSH,add_mulVec]
  simp only [Pi.add_apply,mulVec_diagonal]
  change (∑j:Fin N,pairedEdgeD g i j)*v i+
    ∑j:Fin N,pairedEdgeD g i j*v j=_
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma paired_L_action(g:Fin N→Fin N→ℂ)(v:Fin N→ℝ)(i:Fin N):
    (pairedCSL g *ᵥ v) i=∑j:Fin N,pairedEdgeD g i j*(v i-v j):=by
  rw [pairedCSL,sub_mulVec]
  simp only [Pi.sub_apply,mulVec_diagonal]
  change (∑j:Fin N,pairedEdgeD g i j)*v i-
    ∑j:Fin N,pairedEdgeD g i j*v j=_
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma paired_square_form(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))
    (v:Fin N→ℝ)(e:ℝ)(E:e^2=1):
    (∑i:Fin N,∑j:Fin N,pairedEdgeD g i j*(v i+e*v j)^2)/2=
      ∑i:Fin N,∑j:Fin N,v i*pairedEdgeD g i j*(v i+e*v j):=by
  let F(i j:Fin N):ℝ:=v i*pairedEdgeD g i j*(v i+e*v j)
  have S:(∑i:Fin N,∑j:Fin N,F j i)=∑i:Fin N,∑j:Fin N,F i j:=Finset.sum_comm
  have T:(∑i:Fin N,∑j:Fin N,pairedEdgeD g i j*(v i+e*v j)^2)=
      (∑i:Fin N,∑j:Fin N,F i j)+(∑i:Fin N,∑j:Fin N,F j i):=by
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [F]
    rw [paired_D_symmetric g P i j]
    linear_combination pairedEdgeD g i j*(v j)^2*E
  rw [T,S]
  change ((∑i:Fin N,∑j:Fin N,F i j)+(∑i:Fin N,∑j:Fin N,F i j))/2=_
  ring

theorem paired_H_energy(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))(v:Fin N→ℝ):
    v ⬝ᵥ (pairedCSH g *ᵥ v)=
      (∑i:Fin N,∑j:Fin N,pairedEdgeD g i j*(v i+v j)^2)/2:=by
  unfold dotProduct
  simp_rw [paired_H_action,Finset.mul_sum]
  simpa [mul_assoc] using (paired_square_form g P v 1 (by norm_num)).symm

theorem paired_L_energy(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))(v:Fin N→ℝ):
    v ⬝ᵥ (pairedCSL g *ᵥ v)=
      (∑i:Fin N,∑j:Fin N,pairedEdgeD g i j*(v i-v j)^2)/2:=by
  unfold dotProduct
  simp_rw [paired_L_action,Finset.mul_sum]
  simpa [sub_eq_add_neg,mul_assoc] using (paired_square_form g P v (-1) (by norm_num)).symm

lemma paired_H_hermitian(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j)):
    (pairedCSH g).IsHermitian:=by
  ext i j
  by_cases E:i=j
  · subst j; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply,pairedCSH,diagonal_apply,E,Ne.symm E,paired_D_symmetric g P i j]

lemma paired_L_hermitian(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j)):
    (pairedCSL g).IsHermitian:=by
  ext i j
  by_cases E:i=j
  · subst j; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply,pairedCSL,diagonal_apply,E,Ne.symm E,paired_D_symmetric g P i j]

theorem paired_H_posDef(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))
    (D:∀i j,0<pairedEdgeD g i j):(pairedCSH g).PosDef:=by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨paired_H_hermitian g P,?_⟩
  intro v V
  have E:∃i,v i≠0:=by
    by_contra! H
    exact V (funext H)
  obtain ⟨i,I⟩:=E
  change 0 < v ⬝ᵥ (pairedCSH g *ᵥ v)
  rw [paired_H_energy g P]
  apply div_pos _ (by norm_num)
  apply sum_pos'
  · intro a _
    exact sum_nonneg (fun b _=>mul_nonneg (D a b).le (sq_nonneg _))
  · refine ⟨i,mem_univ _,?_⟩
    apply sum_pos'
    · intro b _
      exact mul_nonneg (D i b).le (sq_nonneg _)
    · exact ⟨i,mem_univ _,mul_pos (D i i) (sq_pos_of_ne_zero (by intro Z; exact I (by linarith) :v i+v i≠0))⟩

theorem paired_L_posSemidef(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))
    (D:∀i j,0<pairedEdgeD g i j):(pairedCSL g).PosSemidef:=by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨paired_L_hermitian g P,?_⟩
  intro v
  change 0 ≤ v ⬝ᵥ (pairedCSL g *ᵥ v)
  rw [paired_L_energy g P]
  exact div_nonneg (sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (D i j).le (sq_nonneg _)))) (by norm_num)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
