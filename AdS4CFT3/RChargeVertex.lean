import AdS4CFT3.RPolarization

/-! # Charged components of the SO(8) boundary cubic
The charge-two field is the genuine complex bilinear zᵀSz, not an abstract
label. The SU(4) mixed trilinear follows by real matrix multiplication. -/
namespace AdS4CFT3.RChargeVertex
open RPolarization ProtectedThreePoint
open scoped ComplexConjugate
noncomputable section

def bar (A:M4) : M4 := A.map (starRingEnd ℂ)
def odd (S:M4) : Mat := ren (charged S)
theorem rr_bar (A:M4) : rr (bar A)=rr A := rfl
theorem ii_bar (A:M4) : ii (bar A)= -ii A := rfl

theorem odd_odd (S T : M4) : odd S*odd T=embed (bar S*T) := by
  unfold odd embed;rw [←map_mul];congr 1
  rw [charged,charged,Matrix.fromBlocks_multiply,block,rr_mul,ii_mul,rr_bar,ii_bar]
  simp [sub_eq_add_neg,add_comm]
theorem even_odd (A S : M4) : embed A*odd S=odd (bar A*S) := by
  unfold odd embed;rw [←map_mul];congr 1
  rw [block,charged,Matrix.fromBlocks_multiply,charged,rr_mul,ii_mul,rr_bar,ii_bar]
  simp [sub_eq_add_neg,add_comm]
theorem odd_even (S A : M4) : odd S*embed A=odd (S*A) := by
  unfold odd embed;rw [←map_mul];congr 1
  rw [charged,block,Matrix.fromBlocks_multiply,charged,rr_mul,ii_mul]
  simp [sub_eq_add_neg,add_comm]

theorem odd_trace (S : M4) : (odd S).trace=0 := by rw [odd,ren_trace,charged_trace]

theorem charges (H A S T U : M4) :
    (embed H*odd S).trace=0 ∧ (odd S*odd T).trace=2*(bar S*T).trace.re ∧
    orient (embed H) (embed A) (odd S)=0 ∧ orient (odd S) (odd T) (odd U)=0 ∧
    orient (embed H) (odd S) (odd T)=2*((H*(bar S*T)).trace+(H*(bar T*S)).trace).re := by
  simp only [orient,Matrix.mul_assoc]
  simp only [even_odd,odd_even,odd_odd,←embed_mul,odd_trace,
    embed_trace,Complex.add_re,add_zero,true_and];ring

structure Charged where
  val : M4
  symm : val.IsSymm

def polar (S : Charged) : Polar where
  val:=odd S.val
  symm:=by
    change ((charged S.val).submatrix idx.symm idx.symm).IsSymm
    apply Matrix.IsSymm.submatrix
    apply Matrix.IsSymm.ext
    rintro (i|i) (j|j) <;> simp [charged,rr,ii,Matrix.fromBlocks,S.symm.apply i j]
  traceless:=odd_trace _

/-- Complex flavor fields and the independent real-index vector on the
realification. The physical canonical real field is √2 times 'coordinates'
if each circular complex scalar has Green function 1/(4πr). -/
def coordinates (z : Fin 4→ℂ) : Fin 4⊕Fin 4→ℝ := Sum.elim (fun i=>(z i).re) (fun i=>(z i).im)
def realQuad (M:S8) (z : Fin 4→ℂ) := ∑ i,∑ j,coordinates z i*M i j*coordinates z j
def neutralQuad (H:M4) (z : Fin 4→ℂ) := ∑ i,∑ j,conj (z i)*H i j*z j
def plus (S:M4) (z : Fin 4→ℂ) := ∑ i,∑ j,z i*S i j*z j

theorem fields (H S : M4) (z : Fin 4→ℂ) :
    realQuad (block H+charged S) z=(neutralQuad H z+plus S z).re := by
  simp only [realQuad,neutralQuad,plus,Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Fintype.sum_sum_type,coordinates,Sum.elim_inl,Sum.elim_inr,
    block,charged,Matrix.add_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,rr,ii,Matrix.map_apply,Matrix.neg_apply]
  try simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  try simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  ring

/-- Actual U(1) charge, for an arbitrary scalar phase. -/
theorem phase (H S : M4) (z : Fin 4→ℂ) (u : ℂ) (hu : conj u*u=1) :
    neutralQuad H (fun i=>u*z i)=neutralQuad H z ∧ plus S (fun i=>u*z i)=u^2*plus S z := by
  constructor
  · unfold neutralQuad
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [map_mul];linear_combination (conj (z i)*H i j*z j)*hu
  · simp only [plus,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring

#print axioms charges
#print axioms fields
end
end AdS4CFT3.RChargeVertex
