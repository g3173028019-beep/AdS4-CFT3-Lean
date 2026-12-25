import AdS4CFT3.DiracAngular
/-! # Spin-1 vector curl on each S³ angular orbital block
Use an oriented left-invariant coframe with the curl sign for which the
invariant frame has eigenvalue +2. Then C=2+2 L·S in the spin-one fiber.
Conserved weight w=q+r. No spectral multiplicities are assumed: each fiber
is explicitly indexed and its at-most-3-dimensional determinant computed.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular.Vector
open Matrix
abbrev RawV (l : ℕ) := Fin 3 × Fin (l+1)
def wt {l:ℕ} (a:RawV l) : Fin (l+3) := ⟨a.1.val+a.2.val,by have := a.1.isLt;have := a.2.isLt;omega⟩
def lo (l w:ℕ) := w-l
def cnt (l w:ℕ) := min 2 w+1-lo l w
/-- r indexes a spin-one magnetic state (m_s=r−1); q=w−r is the orbital.
The off-diagonal entries are the actual L₊S₋ and L₋S₊ ladder products. -/
def curlEntry (l w r s : ℕ) : ℂ :=
  if r=s then 2+2*((w:ℂ)-r-(l:ℂ)/2)*((r:ℂ)-1)
  else if r+1=s then (s:ℂ)*((l:ℂ)-w+s)
  else if r=s+1 then (2-(s:ℂ))*((w:ℂ)-s) else 0
def curlMatrix (l : ℕ) : Matrix (RawV l) (RawV l) ℂ :=
  Matrix.of fun a b => if wt a=wt b then curlEntry l (wt a) a.1 b.1 else 0
def charEntry (l w r s : ℕ) (t : ℂ) : ℂ := (if r=s then t else 0)-curlEntry l w r s
def numBlock (l w m offset : ℕ) (t : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => charEntry l w (a.val+offset) (b.val+offset) t
def blockDet (l w : ℕ) (t : ℂ) : ℂ := (numBlock l w (cnt l w) (lo l w) t).det

private theorem all_weights (l : ℕ) : Function.Surjective (@wt l) := by
  intro w
  have hw := w.isLt
  refine ⟨(⟨min 2 w.val,by omega⟩,⟨w.val-min 2 w.val,by omega⟩),Fin.ext ?_⟩
  dsimp [wt];omega
private def state {l : ℕ} (w : Fin (l+3)) (i : Fin (cnt l w.val)) : RawV l :=
  (⟨i.val+lo l w.val,by have hi:=i.isLt;have hw:=w.isLt;unfold cnt lo at *;omega⟩,
   ⟨w.val-(i.val+lo l w.val),by have hi:=i.isLt;have hw:=w.isLt;unfold cnt lo at *;omega⟩)
private theorem state_wt {l : ℕ} (w : Fin (l+3)) (i : Fin (cnt l w.val)) : wt (state w i)=w := by
  apply Fin.ext;dsimp [wt,state]
  have hi:=i.isLt;have hw:=w.isLt;unfold cnt lo at *;omega
private def fiberEquiv (l : ℕ) (w : Fin (l+3)) : Fin (cnt l w.val) ≃ {a : RawV l // wt a=w} where
  toFun i := ⟨state w i,state_wt w i⟩
  invFun a := ⟨a.val.1.val-lo l w.val,by
    have hh:= congrArg Fin.val a.property;dsimp [wt] at hh
    have h1:=a.val.1.isLt;have h2:=a.val.2.isLt;unfold cnt lo;omega⟩
  left_inv i := by
    apply Fin.ext;dsimp [state];omega
  right_inv a := by
    apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    all_goals have hh:=congrArg Fin.val a.property;dsimp [wt] at hh
              have h1:=a.val.1.isLt;have h2:=a.val.2.isLt;dsimp [state,lo];omega
private theorem eval_spectral {l : ℕ} (t : ℂ) (a b : RawV l) :
    spectralMatrix t (curlMatrix l) a b = if wt a=wt b then charEntry l (wt a) a.1 b.1 t else 0 := by
  have h (hh : wt a=wt b) : a=b ↔ a.1.val=b.1.val := by
    refine ⟨fun e => congrArg (fun x:RawV l => x.1.val) e,fun hs => ?_⟩
    apply Prod.ext (Fin.ext hs);apply Fin.ext
    have he:=congrArg Fin.val hh;dsimp [wt] at he;omega
  by_cases he : wt a=wt b
  · simp [spectralMatrix,curlMatrix,charEntry,Matrix.diagonal_apply,he,h he]
  · have hn : a≠b := fun e => he (congrArg wt e)
    simp [spectralMatrix,curlMatrix,Matrix.diagonal_apply,he,hn]
theorem curl_factor (l : ℕ) (t : ℂ) :
    (spectralMatrix t (curlMatrix l)).det = ∏w : Fin (l+3),blockDet l w t := by
  let A := spectralMatrix t (curlMatrix l)
  have hB : A.BlockTriangular wt := by
    intro a b h;change spectralMatrix t (curlMatrix l) a b=0
    simp [eval_spectral,h.ne']
  rw [hB.det,Finset.image_univ_of_surjective (all_weights l)]
  apply Finset.prod_congr rfl;intro w _
  let e:=fiberEquiv l w
  rw [←Matrix.det_submatrix_equiv_self e]
  apply congrArg Matrix.det
  ext i j
  change spectralMatrix t (curlMatrix l) (state w i) (state w j)=_
  simp only [eval_spectral,state_wt,↓reduceIte]
  rfl

private theorem lower_end (l : ℕ) (t : ℂ) : blockDet l 0 t = t-((l:ℂ)+2) := by
  rw [blockDet,show cnt l 0=1 by unfold cnt lo;omega,show lo l 0=0 by unfold lo;omega,Matrix.det_fin_one]
  simp [numBlock,charEntry,curlEntry];ring
private theorem upper_end (l : ℕ) (t : ℂ) : blockDet l (l+2) t = t-((l:ℂ)+2) := by
  have h : cnt l (l+2)=1 := by unfold cnt lo;omega
  have hl : lo l (l+2)=2 := by unfold lo;omega
  rw [blockDet,h,hl,Matrix.det_fin_one]
  simp [numBlock,charEntry,curlEntry];ring
private theorem lower_pair {l : ℕ} (hl : 0<l) (t : ℂ) :
    blockDet l 1 t=(t-((l:ℂ)+2))*t := by
  have h : cnt l 1=2 := by unfold cnt lo;omega
  have h0 : lo l 1=0 := by unfold lo;omega
  rw [blockDet,h,h0,Matrix.det_fin_two]
  simp [numBlock,charEntry,curlEntry];ring
private theorem upper_pair {l : ℕ} (hl : 0<l) (t : ℂ) :
    blockDet l (l+1) t=(t-((l:ℂ)+2))*t := by
  have h : cnt l (l+1)=2 := by unfold cnt lo;omega
  have h0 : lo l (l+1)=1 := by unfold lo;omega
  rw [blockDet,h,h0,Matrix.det_fin_two]
  simp [numBlock,charEntry,curlEntry];ring
private theorem middle {l w : ℕ} (hw : 2≤w) (hl : w≤l) (t : ℂ) :
    blockDet l w t=(t-((l:ℂ)+2))*t*(t+(l:ℂ)) := by
  have h : cnt l w=3 := by unfold cnt lo;omega
  have h0 : lo l w=0 := by unfold lo;omega
  rw [blockDet,h,h0,Matrix.det_fin_three]
  norm_num [numBlock,charEntry,curlEntry]
  ring

/-- The transverse branches have eigenvalues +(ℓ+2), −ℓ, while the
longitudinal channel has eigenvalue zero. This is the full characteristic
polynomial on the angular states, including the edge cases ℓ=0,1. -/
theorem curl_spectral_polynomial (l : ℕ) (t : ℂ) :
    (spectralMatrix t (curlMatrix l)).det =
      (t-((l:ℂ)+2))^(l+3)*t^(if l=0 then 0 else l+1)*(t+(l:ℂ))^(l-1) := by
  rw [curl_factor]
  match l with
  | 0 =>
    rw [Fin.prod_univ_three]
    have hh (w : ℕ) (hw : w≤2) : blockDet 0 w t=t-2 := by
      rw [blockDet,show cnt 0 w=1 by unfold cnt lo;omega,
        show lo 0 w=w by unfold lo;omega,Matrix.det_fin_one]
      simp [numBlock,charEntry,curlEntry]
    change blockDet 0 0 t*blockDet 0 1 t*blockDet 0 2 t=_
    rw [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)]
    norm_num;ring
  | 1 =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_two]
    change blockDet 1 0 t*(blockDet 1 1 t*(blockDet 1 2 t*blockDet 1 3 t))=_
    rw [lower_end,lower_pair (by decide : 0<1),upper_pair (by decide : 0<1),upper_end]
    norm_num;ring
  | m+2 =>
    let A := t-((m:ℂ)+2+2)
    let B := t+((m:ℂ)+2)
    have hmid (i:Fin (m+1)) : blockDet (m+2) (i.val+2) t = A*t*B := by
      have hh : i.val+2≤m+2 := by have := i.isLt;omega
      simpa [A,B] using middle (w := i.val+2) (l := m+2) (by omega) hh t
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
    change blockDet (m+2) 0 t*(blockDet (m+2) 1 t*
      ((∏ i:Fin (m+1),blockDet (m+2) (i.val+2) t)*blockDet (m+2) ((m+2)+1) t*
       blockDet (m+2) ((m+2)+2) t))=_
    rw [lower_end,lower_pair (by omega),upper_pair (by omega),upper_end]
    simp_rw [hmid]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,
      Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel_right]
    change A*(A*t*((A*t*B)^(m+1)*(A*t)*A)) = A^((m+2)+3)*t^((m+2)+1)*B^(m+1)
    rw [show m+2+3=(m+1)+4 by omega,show m+2+1=(m+1)+2 by omega,
      pow_add A _ 4,pow_add t _ 2,mul_pow,mul_pow];ring
#print axioms curl_spectral_polynomial
end AdS4CFT3.OneLoop.Angular.Vector
