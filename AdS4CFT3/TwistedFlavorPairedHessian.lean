import AdS4CFT3.TwistedBaryonicGenuine
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Exact real paired-coordinate Hessian of the original logarithmic
Bethe Jacobian. The diagonal scattering pole is nilpotent in the
original Jacobian but appears only in its angular stiffness block.
This is the prerequisite for peeling off the true wall factors,
rather than bounding the unnormalized determinant by a polynomial. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

def pairBasis (N:ℕ):Matrix (Cartan N) (Cartan N) ℂ:=
  Matrix.fromBlocks 1 (I • (1:Matrix (Fin N) (Fin N) ℂ)) 1 (-I • (1:Matrix (Fin N) (Fin N) ℂ))

def pairBasisInv (N:ℕ):Matrix (Cartan N) (Cartan N) ℂ:=
  Matrix.fromBlocks ((1/2:ℂ) • (1:Matrix (Fin N) (Fin N) ℂ))
    ((1/2:ℂ) • (1:Matrix (Fin N) (Fin N) ℂ))
    ((-I/2:ℂ) • (1:Matrix (Fin N) (Fin N) ℂ))
    ((I/2:ℂ) • (1:Matrix (Fin N) (Fin N) ℂ))

theorem pair_basis_inverse (N:ℕ):pairBasisInv N*pairBasis N=1:=by
  unfold pairBasisInv pairBasis
  rw [Matrix.fromBlocks_multiply]
  ext u v
  cases u <;> cases v <;>simp [Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.fromBlocks]
  all_goals split_ifs <;> first | (norm_num;ring) | (apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im])
  all_goals norm_num [Complex.I_sq]

def pairRe {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ:=fun i j=>(G i j).re
def pairDiss {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ:=fun i j=> -(G i j).im
def rowTotals {N:ℕ}(M:Matrix (Fin N) (Fin N) ℝ)(i:Fin N):ℝ:=∑j,M i j

def radialBlock {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ:=
  Matrix.diagonal (rowTotals (pairDiss G))-pairDiss G
def angularBlock {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ:=
  Matrix.diagonal (rowTotals (pairDiss G))+pairDiss G
def mixedBlock {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ:=
  k • (1:Matrix (Fin N) (Fin N) ℝ)-Matrix.diagonal (rowTotals (pairRe G))-pairRe G
def pairedJacReal {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ):Matrix (Cartan N) (Cartan N) ℝ:=
  Matrix.fromBlocks (mixedBlock k G).transpose (-angularBlock G) (radialBlock G) (mixedBlock k G)

theorem anti_conj_parts {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i):
    (∀i j,pairRe G j i= -pairRe G i j) ∧ (∀i j,pairDiss G j i=pairDiss G i j):=by
  constructor
  · intro i j
    have e:=congrArg Complex.re (h i j)
    simp [pairRe] at *
    linarith
  · intro i j
    have e:=congrArg Complex.im (h i j)
    simp [pairDiss] at *
    linarith

theorem paired_matrix_transform {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i):
    pairBasisInv N*jMatrix (k:ℂ) G*pairBasis N=
      (Complex.ofRealHom.mapMatrix (pairedJacReal k G)):=by
  obtain ⟨hr,hi⟩:=anti_conj_parts G h
  have re (i j:Fin N):(G j i).re=-(G i j).re:=hr i j
  have im (i j:Fin N):(G j i).im=(G i j).im:=by have e:=hi i j;unfold pairDiss at e;linarith
  have col (j:Fin N):∑i,G i j=∑i, -star (G j i):=by
    apply sum_congr rfl;intro i _;rw [h,neg_neg]
  have row (i:Fin N):∑j,G i j= ((∑j,(G i j).re:ℝ):ℂ)+I*((∑j,(G i j).im:ℝ):ℂ):=by
    rw [Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _
    exact (Complex.re_add_im (G i j)).symm.trans (by ring)
  have colRep (i:Fin N):∑ j,G j i= -((∑ j,(G i j).re:ℝ):ℂ)+I*((∑ j,(G i j).im:ℝ):ℂ):=by
    rw [col]
    simp only [Finset.sum_neg_distrib,←star_sum,row]
    simp
    ring
  have entryRep (i j:Fin N):G i j=((G i j).re:ℂ)+I*((G i j).im:ℂ):=by exact (Complex.re_add_im (G i j)).symm.trans (by ring)
  have diagRe (i:Fin N):(G i i).re=0:=by linarith [re i i]
  -- direct entry-level equality; the block basis operations are only
  -- permutation/linear combinations of the actual Jacobian.
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp [pairBasis,pairBasisInv,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,Matrix.smul_apply,jMatrix,
        pairedJacReal,mixedBlock,Matrix.transpose_apply,Matrix.sub_apply,rowTotals,pairRe,
        Matrix.diagonal_apply,Complex.ofReal_sum]
      split_ifs with e
      · subst j
        rw [row i,colRep i,entryRep i i,diagRe]
        push_cast
        ring_nf
        simp [Complex.I_sq,sub_eq_add_neg]
      · rw [entryRep j i,entryRep i j,re i j,im i j]
        push_cast
        ring_nf
        simp [Complex.I_sq]
    | inr j =>
      simp [pairBasis,pairBasisInv,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,Matrix.smul_apply,jMatrix,
        pairedJacReal,angularBlock,Matrix.add_apply,Matrix.neg_apply,rowTotals,pairDiss,
        Matrix.diagonal_apply,Complex.ofReal_sum]
      split_ifs with e
      · subst j
        rw [row i,colRep i,entryRep i i,diagRe]
        push_cast
        ring_nf
        simp [Complex.I_sq,sub_eq_add_neg]
      · rw [entryRep j i,entryRep i j,re i j,im i j]
        push_cast
        ring_nf
        simp [Complex.I_sq]
  | inr i =>
    cases v with
    | inl j =>
      simp [pairBasis,pairBasisInv,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,Matrix.smul_apply,jMatrix,
        pairedJacReal,radialBlock,Matrix.sub_apply,rowTotals,pairDiss,
        Matrix.diagonal_apply,Complex.ofReal_sum]
      split_ifs with e
      · subst j
        rw [row i,colRep i,entryRep i i,diagRe]
        push_cast
        ring_nf
        simp [Complex.I_sq,sub_eq_add_neg]
      · rw [entryRep j i,entryRep i j,re i j,im i j]
        push_cast
        ring_nf
        simp [Complex.I_sq]
    | inr j =>
      simp [pairBasis,pairBasisInv,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,Matrix.smul_apply,jMatrix,
        pairedJacReal,mixedBlock,Matrix.sub_apply,rowTotals,pairRe,
        Matrix.diagonal_apply,Complex.ofReal_sum]
      split_ifs with e
      · subst j
        rw [row i,colRep i,entryRep i i,diagRe]
        push_cast
        ring_nf
        simp [Complex.I_sq,sub_eq_add_neg]
      · rw [entryRep j i,entryRep i j,re i j,im i j]
        push_cast
        ring_nf
        simp [Complex.I_sq,sub_eq_add_neg]

#print axioms pair_basis_inverse
#print axioms paired_matrix_transform
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
