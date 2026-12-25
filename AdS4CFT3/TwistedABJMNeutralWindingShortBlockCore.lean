import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
/-! # Neutral winding words decompose into bounded neutral blocks

A sequence of holonomy trace factors with zero charge in a finite
abelian center group can be reordered into neutral subwords, each
having at most the group cardinality many factors. The finite
pigeonhole argument uses the first card+1 prefCharge charges and extracts
a nonempty consecutive zero-charge word. Applied to the cyclic level
k center it bounds primitive neutral Wilson products by k factors,
independently of N. This is a generator bound, not a degree bound on
interpolating the whole physical finite spectrum.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
variable {α G:Type*}[AddCommGroup G][Fintype G]

def finiteWordCharge(w:α→G)(l:List α):G:=(l.map w).sum

theorem finiteWordCharge_append(w:α→G)(l r:List α):
    finiteWordCharge w (l++r)=finiteWordCharge w l+finiteWordCharge w r:=by
  simp [finiteWordCharge]

theorem finite_charge_short_neutral_slice(w:α→G)(l:List α)
    (L:Fintype.card G≤l.length):
    ∃pre b tail:List α,l=pre++b++tail ∧ 0<b.length ∧
      b.length≤Fintype.card G ∧ finiteWordCharge w b=0:=by
  let n:=Fintype.card G
  let prefCharge:Fin (n+1)→G:=fun i=>finiteWordCharge w (l.take i.val)
  have NI:¬Function.Injective prefCharge:=by
    intro H
    have C:=Fintype.card_le_of_injective prefCharge H
    simp only [Fintype.card_fin] at C
    dsimp [n] at C
    omega
  obtain ⟨i,j,E,ne⟩:=Function.not_injective_iff.mp NI
  have NV:i.val≠j.val:=fun H=>ne (Fin.ext H)
  obtain ⟨i,j,E,step⟩:∃i j:Fin (n+1),prefCharge i=prefCharge j∧i.val<j.val:=by
    rcases lt_or_gt_of_ne NV with lt|gt
    · exact ⟨i,j,E,lt⟩
    · exact ⟨j,i,E.symm,gt⟩
  let pre:=l.take i.val
  let b:=(l.drop i.val).take (j.val-i.val)
  let tail:=l.drop j.val
  have T:pre++b=l.take j.val:=by
    dsimp only [pre,b]
    rw [←List.take_add,show i.val+(j.val-i.val)=j.val by omega]
  have D:l=pre++b++tail:=by
    rw [T]
    exact (List.take_append_drop _ _).symm
  have HJ:j.val≤l.length:=by
    have h:=j.isLt
    dsimp [n] at h
    omega
  have BL:b.length=j.val-i.val:=by
    dsimp only [b]
    rw [List.length_take,List.length_drop,min_eq_left (by omega)]
  have Z:finiteWordCharge w b=0:=by
    change finiteWordCharge w pre=finiteWordCharge w (l.take j.val) at E
    rw [←T,finiteWordCharge_append] at E
    exact add_left_cancel (b:=finiteWordCharge w b) (c:=0) (by simpa only [add_zero] using E.symm)
  refine ⟨pre,b,tail,D,by rw [BL];omega,?_,Z⟩
  rw [BL]
  have h:=j.isLt
  dsimp [n] at h
  omega

theorem finite_neutral_word_decomposition(w:α→G)(l:List α)(Z:finiteWordCharge w l=0):
    ∃blocks:List (List α),
      (∀b∈blocks,0<b.length∧b.length≤Fintype.card G∧finiteWordCharge w b=0)∧
        blocks.flatten.Perm l:=by
  by_cases E:l=[]
  · subst l
    exact ⟨[],by simp,List.Perm.refl _⟩
  by_cases S:l.length≤Fintype.card G
  · refine ⟨[l],?_,by simp⟩
    intro b hb
    have h:b=l:=by simpa using hb
    subst b
    exact ⟨List.length_pos_iff.mpr E,S,Z⟩
  obtain ⟨pre,b,tail,D,Lb,Ub,Zb⟩:=finite_charge_short_neutral_slice w l (le_of_lt (lt_of_not_ge S))
  let r:=pre++tail
  have P:(b++r).Perm l:=by
    rw [D,List.append_assoc]
    exact List.perm_append_comm_assoc b pre tail
  have lr:r.length<l.length:=by
    have A:=P.length_eq
    rw [List.length_append] at A
    omega
  have Zr:finiteWordCharge w r=0:=by
    have F:finiteWordCharge w (b++r)=finiteWordCharge w l:=
      (P.map w).sum_eq
    rw [finiteWordCharge_append,Zb,zero_add,Z] at F
    exact F
  obtain ⟨bs,Bs,PB⟩:=finite_neutral_word_decomposition w r Zr
  refine ⟨b::bs,?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with E|E
    · subst c
      exact ⟨Lb,Ub,Zb⟩
    · exact Bs c E
  · change (b++bs.flatten).Perm l
    exact (PB.append_left b).trans P
termination_by l.length
decreasing_by exact lr

#print axioms finite_neutral_word_decomposition
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
