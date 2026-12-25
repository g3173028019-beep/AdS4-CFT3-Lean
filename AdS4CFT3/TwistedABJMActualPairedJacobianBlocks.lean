import AdS4CFT3.TwistedABJMCyclicPhysicalJacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-!
# Exact real block reduction of the true paired CS Jacobian

The paired physical edge has g_ji = -conjugate(g_ij).  Let R=Re g
and D=-Im g; R is skew and D symmetric.  In common-real and
relative-imaginary coordinates the original complex logarithmic
Bethe Jacobian is similar to [[K,-H],[L,K^T]], with
K=kI-diag(sum R)+R, H=diag(sum D)+D, L=diag(sum D)-D.
No uniform spacing, spectral estimate, or angular margin is assumed.
-/
noncomputable section
set_option linter.unusedSimpArgs false
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex Finset
variable {N:ℕ}
abbrev RealPairMatrix (N:ℕ):=Matrix (Fin N) (Fin N) ℝ
abbrev PairNode (N:ℕ):=Fin N⊕Fin N

def pairedEdgeR (g:Fin N→Fin N→ℂ):RealPairMatrix N:=Matrix.of fun i j=>(g i j).re
def pairedEdgeD (g:Fin N→Fin N→ℂ):RealPairMatrix N:=Matrix.of fun i j=> -(g i j).im

def pairedCSK (k:ℝ) (g:Fin N→Fin N→ℂ):RealPairMatrix N:=
  diagonal (fun i=>k-∑j:Fin N,pairedEdgeR g i j)+pairedEdgeR g
def pairedCSH (g:Fin N→Fin N→ℂ):RealPairMatrix N:=
  diagonal (fun i=>∑j:Fin N,pairedEdgeD g i j)+pairedEdgeD g
def pairedCSL (g:Fin N→Fin N→ℂ):RealPairMatrix N:=
  diagonal (fun i=>∑j:Fin N,pairedEdgeD g i j)-pairedEdgeD g

def pairedCSRealBlock (k:ℝ) (g:Fin N→Fin N→ℂ):Matrix (PairNode N) (PairNode N) ℝ:=
  Matrix.fromBlocks (pairedCSK k g) (-pairedCSH g) (pairedCSL g) (pairedCSK k g)ᵀ

def pairedCSChange (N:ℕ):Matrix (PairNode N) (PairNode N) ℂ:=
  Matrix.fromBlocks 1 (I • 1) 1 ((-I) • 1)

lemma paired_real_skew (g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j)) (i j:Fin N):
    (g j i).re= -(g i j).re:=by rw [P]; simp

lemma paired_imag_symm (g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j)) (i j:Fin N):
    (g j i).im=(g i j).im:=by rw [P]; simp

lemma actual_edge_blocks (k:ℝ) (g:Fin N→Fin N→ℂ):
    edgeJacobian (k:ℂ) g=Matrix.fromBlocks
      (diagonal (fun i=>(k:ℂ)-∑j:Fin N,g i j)) (Matrix.of g)
      (-(Matrix.of g)ᵀ) (diagonal (fun i=>(k:ℂ)+∑j:Fin N,g j i)):=by
  ext i j
  cases i <;> cases j <;>simp [edgeJacobian,Matrix.diagonal_apply]

theorem actual_paired_CS_change_intertwines (k:ℝ) (g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j)):
    edgeJacobian (k:ℂ) g * pairedCSChange N =
      pairedCSChange N * (pairedCSRealBlock k g).map (fun x:ℝ=>(x:ℂ)):=by
  rw [actual_edge_blocks,pairedCSChange,pairedCSRealBlock,fromBlocks_map,
    fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj]
  have R(i j:Fin N): (g j i).re= -(g i j).re:=paired_real_skew g P i j
  have D(i j:Fin N): (g j i).im=(g i j).im:=paired_imag_symm g P i j
  have RowR(i:Fin N):(∑j:Fin N,(g j i).re)= -(∑j:Fin N,(g i j).re):=by
    rw [←Finset.sum_neg_distrib]
    exact sum_congr rfl (fun j _=>R i j)
  have RowD(i:Fin N):(∑j:Fin N,(g j i).im)=∑j:Fin N,(g i j).im:=
    sum_congr rfl (fun j _=>D i j)
  simp only [Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.map_apply,Matrix.transpose_apply,Matrix.of_apply,
      pairedCSK,pairedCSH,pairedCSL,pairedEdgeR,pairedEdgeD,diagonal_apply]
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        Complex.re_sum,Complex.im_sum,zero_mul,mul_zero,mul_one,one_mul,
        add_zero,zero_add,sub_zero,zero_sub,neg_neg,RowR,RowD,Finset.sum_neg_distrib] <;>
      (by_cases E:i=j
       · subst j
         have Z:(g i i).re=0:=by linarith [R i i]
         simp [Z,RowR,RowD,Finset.sum_neg_distrib] <;>ring
       · simp [E,Ne.symm E,R i j,D i j,RowR,RowD,Finset.sum_neg_distrib] <;>ring)

lemma paired_CS_change_det_nonzero (N:ℕ):(pairedCSChange N).det≠0:=by
  rw [pairedCSChange,Matrix.det_fromBlocks_one₁₁,Matrix.one_mul]
  have E:((-I) • (1:Matrix (Fin N) (Fin N) ℂ)-I • 1)=(-2*I) • (1:Matrix (Fin N) (Fin N) ℂ):=by
    rw [←sub_smul]
    congr 1
    ring
  rw [E,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ (mul_ne_zero (by norm_num) I_ne_zero)

theorem actual_paired_CS_det_real_block (k:ℝ) (g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j)):
    (edgeJacobian (k:ℂ) g).det=((pairedCSRealBlock k g).det:ℂ):=by
  have E:=congrArg Matrix.det (actual_paired_CS_change_intertwines k g P)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm (pairedCSChange N).det] at E
  have F:=mul_right_cancel₀ (paired_CS_change_det_nonzero N) E
  rw [F]
  exact (RingHom.map_det Complex.ofRealHom _).symm

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
