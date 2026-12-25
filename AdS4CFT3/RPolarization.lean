import AdS4CFT3.ProtectedThreePoint
import AdS4CFT3.MesonGaussian
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # SO(8) polarizations and the SU(4) neutral meson embedding
A realification, on actual matrix indices with complex flavor matrices, not
an identification of numerical tensor labels. -/
namespace AdS4CFT3.RPolarization
open ProtectedThreePoint
noncomputable section
abbrev M4 := ABJM.ColorMatrix 4
abbrev R4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev S8 := Matrix (Fin 4⊕Fin 4) (Fin 4⊕Fin 4) ℝ
def idx : Fin 4⊕Fin 4 ≃ Fin 8 := finSumFinEquiv
def ren := Matrix.reindexRingEquiv ℝ idx
def rr (A : M4) : R4 := A.map Complex.re
def ii (A : M4) : R4 := A.map Complex.im
def block (A : M4) : S8 := Matrix.fromBlocks (rr A) (-(ii A)) (ii A) (rr A)
def embed (A : M4) : Mat := ren (block A)

theorem rr_mul (A B : M4) : rr (A*B)=rr A*rr B-ii A*ii B := by
  ext i j;simp [rr,ii,Matrix.mul_apply,Complex.mul_re,Finset.sum_sub_distrib,Complex.re_sum]
theorem ii_mul (A B : M4) : ii (A*B)=rr A*ii B+ii A*rr B := by
  ext i j;simp [rr,ii,Matrix.mul_apply,Complex.mul_im,Finset.sum_add_distrib,Complex.im_sum]

theorem embed_mul (A B : M4) : embed (A*B)=embed A*embed B := by
  unfold embed;rw [←map_mul];congr 1
  rw [block,block,block,Matrix.fromBlocks_multiply,rr_mul,ii_mul]
  simp [sub_eq_add_neg,add_comm]

theorem ren_trace (M : S8) : (ren M).trace=M.trace := by
  exact idx.symm.sum_comp (fun i=>M i i)

theorem embed_trace (A : M4) : (embed A).trace=2*A.trace.re := by
  rw [embed,ren_trace,block,Matrix.trace_fromBlocks,rr]
  have hh := AddMonoidHom.map_trace Complex.reAddGroupHom A
  change (A.trace).re=(A.map Complex.re).trace at hh
  rw [←hh];ring

theorem block_symm {A : M4} (ha : A.IsHermitian) : (block A).IsSymm := by
  apply Matrix.IsSymm.ext
  have hre (i j : Fin 4) : (A j i).re=(A i j).re:=by
    simpa [Complex.star_def] using congrArg Complex.re (ha.apply i j)
  have him (i j : Fin 4) : -(A j i).im=(A i j).im:=by
    simpa [Complex.star_def] using congrArg Complex.im (ha.apply i j)
  rintro (i|i) (j|j) <;> simp [block,rr,ii,Matrix.fromBlocks,hre j i,him j i,him i j]

structure Neutral where
  val : M4
  herm : val.IsHermitian
  traceless : val.trace=0

def neutral (H : Neutral) : Polar where
  val:=embed H.val
  symm:=(block_symm H.herm).submatrix idx.symm
  traceless:=by rw [embed_trace,H.traceless];simp

theorem pair (A B : M4) : (embed A*embed B).trace=2*(A*B).trace.re := by rw [←embed_mul,embed_trace]
theorem cubic (A B C : M4) :
    orient (embed A) (embed B) (embed C)=2*((A*B*C).trace+(A*C*B).trace).re := by
  unfold orient;simp only [←embed_mul,embed_trace,Complex.add_re];ring

/-- A charge-two sector is a *complex symmetric* 4×4 matrix S; taking a
real polarization includes both it and its conjugate. Together with a Hermitian
SU(4)-neutral traceless matrix this accounts for all of the SO(8) 35_v. -/
def charged (S : M4) : S8 := Matrix.fromBlocks (rr S) (-(ii S)) (-(ii S)) (-(rr S))

def reassemble (H S : M4) := ren (block H+charged S)

def P (M:S8) (i j : Fin 4) := (M (.inl i) (.inl j)+M (.inr i) (.inr j))/2
def U (M:S8) (i j : Fin 4) := (M (.inl i) (.inl j)-M (.inr i) (.inr j))/2
def Q (M:S8) (i j : Fin 4) := (M (.inr i) (.inl j)-M (.inl i) (.inr j))/2
def V (M:S8) (i j : Fin 4) := -(M (.inl i) (.inr j)+M (.inr i) (.inl j))/2

def neutralPart (M : S8) : M4 := fun i j=>⟨P M i j,Q M i j⟩
def chargePart (M : S8) : M4 := fun i j=>⟨U M i j,V M i j⟩

theorem assemble_parts (M:S8) : block (neutralPart M)+charged (chargePart M)=M := by
  ext (i|i) (j|j) <;> simp [block,charged,neutralPart,chargePart,rr,ii,P,Q,U,V,
    Matrix.fromBlocks] <;> ring

theorem parts_assemble (H S : M4) : neutralPart (block H+charged S)=H ∧ chargePart (block H+charged S)=S := by
  constructor <;> ext i j <;> simp [block,charged,neutralPart,chargePart,rr,ii,P,Q,U,V,
    Matrix.fromBlocks] <;>ring

theorem herm_neutral {M : S8} (hm : M.IsSymm) : (neutralPart M).IsHermitian := by
  apply Matrix.IsHermitian.ext;intro i j;apply Complex.ext <;> simp [neutralPart,P,Q,Complex.star_def,
    hm.apply (.inl i) (.inl j),hm.apply (.inr i) (.inr j),hm.apply (.inr i) (.inl j),
    hm.apply (.inl i) (.inr j)] <;>ring

theorem sym_charge {M : S8} (hm : M.IsSymm) : (chargePart M).IsSymm := by
  apply Matrix.IsSymm.ext;intro i j;apply Complex.ext <;> simp [chargePart,U,V,
    hm.apply (.inl i) (.inl j),hm.apply (.inr i) (.inr j),hm.apply (.inr i) (.inl j),
    hm.apply (.inl i) (.inr j)] <;>ring

theorem charged_trace (S : M4) : (charged S).trace=0 := by
  simp [charged]

theorem traceless_neutral {M : S8} (hm : M.IsSymm) (htr : M.trace=0) : (neutralPart M).trace=0 := by
  have ha := congrArg Matrix.trace (assemble_parts M)
  simp only [Matrix.trace_add,charged_trace,add_zero,htr] at ha
  have hb := embed_trace (neutralPart M)
  rw [embed,ren_trace,ha] at hb
  have hc := congrArg Matrix.trace (herm_neutral hm).eq
  rw [Matrix.trace_conjTranspose] at hc
  have him := congrArg Complex.im hc
  simp [Complex.star_def] at him
  apply Complex.ext <;> simp <;> linarith

/-- Every real symmetric traceless SO(8) polarization has a *unique* actual
SU(4)-basis decomposition 15_0 ⊕ 10_{+2} ⊕ 10bar_{−2}. No assumption that
U(1)-charged components are ABJM local operators for general k is made. -/
theorem full (M : Polar) :
    ∃! HS : M4×M4, HS.1.IsHermitian ∧ HS.1.trace=0 ∧ HS.2.IsSymm ∧
      reassemble HS.1 HS.2=M.val := by
  let m := ren.symm M.val
  have he : ren m=M.val:=ren.apply_symm_apply _
  have hs : m.IsSymm:=M.symm.submatrix idx
  have ht : m.trace=0 := by rw [←ren_trace,he,M.traceless]
  refine ⟨(neutralPart m,chargePart m),⟨herm_neutral hs,traceless_neutral hs ht,sym_charge hs,?_⟩,?_⟩
  · rw [reassemble,assemble_parts,he]
  · rintro ⟨H,S⟩ ⟨_,_,_,eqn⟩
    have hh : block H+charged S=m:=ren.injective (eqn.trans he.symm)
    apply Prod.ext
    · rw [←hh,(parts_assemble H S).1]
    · rw [←hh,(parts_assemble H S).2]

#print axioms full
end
end AdS4CFT3.RPolarization
